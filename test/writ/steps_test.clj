(ns writ.steps-test
  "A step of the state graph is the ann of its fn: from the state its
  state parameter takes to the states its result may be in."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.spec :as spec]
            [writ.graph-util :refer [graph-of graph-error spec-of]]))

(def ^:private lights
  ['(refine Green [l (Tuple Keyword Nat)] (= :Green (first l)))
   '(refine Yellow [l (Tuple Keyword Nat)] (= :Yellow (first l)))
   '(refine Red [l (Tuple Keyword Nat)] (= :Red (first l)))])

(deftest each-ann-is-a-step-from-its-state
  (let [[nm m] (apply graph-of (concat lights
                                       '[(ann tick [Green -> (Or Green Yellow)])
                                         (ann tick [Yellow -> Red])
                                         (ann tick [Red -> Green])
                                         (graph {:name signal :start [Green [:Green 0]]})]))]
    (is (= 'signal nm))
    (is (= '{:green Green :yellow Yellow :red Red} (:states m)))
    (is (= {:green {'[tick] #{:green :yellow}} :yellow {'[tick] #{:red}} :red {'[tick] #{:green}}}
           (:edges m)))
    (is (= [:green [:Green 0]] (:start m)))))

(deftest the-state-is-the-first-parameter-of-a-declared-type
  (let [[_ m] (apply graph-of (concat lights '[(ann wait [Nat Red -> (Or Red Green)])]))]
    (is (= {:red {'[wait Nat _] #{:red :green}}} (:edges m)))))

(deftest an-ann-of-plain-types-is-a-signature-only
  (testing "a query into a plain type"
    (is (nil? (apply graph-of (concat lights '[(ann red? [Red -> Bool])])))))
  (testing "a value built from plain ones"
    (is (nil? (apply graph-of (concat lights '[(ann light [Nat -> Green])]))))))

(deftest an-ann-over-the-states-base-is-a-signature-only
  (let [[_ m] (graph-of '(refine Light [l (Tuple Keyword Nat)] true)
                        '(refine Green [l Light] (= :Green (first l)))
                        '(refine Red [l Light] (= :Red (first l)))
                        '(ann tick [Light -> Light])
                        '(ann tick [Green -> Red]))]
    (is (= {:green {'[tick] #{:red}}} (:edges m)))))

(deftest a-guarded-step-keeps-its-state-or-goes-to-its-else
  (let [[_ m] (apply graph-of (concat lights '[(ann stop [Green Nat -> Red])
                                                (when stop (fn [l n] (pos? n)) :else Yellow)]))]
    (is (= {:to #{:red} :when '(fn [l n] (pos? n)) :else :yellow} (get-in m [:edges :green '[stop Nat]])))))

(deftest a-fn-of-several-anns-is-checked-by-the-one-a-call-fits
  (let [sig {:params '[(Or Nat String)] :ret '(Or Nat String)
             :clauses [{:params '[Nat] :ret 'Nat} {:params '[String] :ret 'String}]}
        f (#'writ.spec.instrument/checked 'f (fn [x] (if (string? x) 0 x)) sig {} '[x])]
    (is (= 3 (f 3)))
    (is (re-find #"`f` returns String, but returned 0 for arguments \[\"a\"\]"
                 (try (f "a") "" (catch Throwable t (ex-message t))))))
  (let [sig {:params '[(Or Nat String) (Or Nat String)] :ret 'Nat
             :clauses [{:params '[Nat Nat] :ret 'Nat} {:params '[String String] :ret 'Nat}]}
        f (#'writ.spec.instrument/checked 'f (fn [a b] 0) sig {} '[a b])]
    (is (str/includes? (try (f 1 "a") "" (catch Throwable t (ex-message t)))
                       "which fit none of its anns: [Nat Nat -> Nat], [String String -> Nat]"))))

(deftest a-signature-joins-its-anns
  (let [nm 'writ.steps-test.joined-spec]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'ann ~'refine]]))
                 (~'spec ~'writ.nothing)
                 (~'refine ~'Open [~'a ~'Nat] (~'pos? ~'a))
                 (~'refine ~'Shut [~'a ~'Nat] (~'zero? ~'a))
                 (~'ann ~'close [~'Open ~'-> ~'Shut])
                 (~'ann ~'close [~'Shut ~'-> ~'Shut]))))
    (is (= '{:params [(Or Open Shut)] :ret Shut}
           (dissoc (get-in @spec/registry [nm :anns 'close]) :clauses)))))

(deftest a-rule-names-a-declared-type
  (is (str/includes? (str (apply graph-error (concat lights '[(ann tick [Red -> Green]) (graph {:name g :final [Blue]})])))
                     ":final names Blue, which no `ann` steps from or into and the spec does not declare")))

;; --- a data type's constructors as states -------------------------------------

(deftest a-constructor-is-a-state
  (let [[_ m] (graph-of '(data Door (Opened Nat) (Shut Nat))
                        '(ann close-door [Opened -> Shut]))]
    (is (= '{:opened Opened :shut Shut} (:states m)))
    (is (= {:opened {'[close-door] #{:shut}}} (:edges m)))))

(deftest a-constructor-state-holds-the-values-built-with-it
  (let [tenv (spec/type-env 'writ.spec-demo.door-spec)]
    (is (every? #(= :Shut (first %)) (spec/sample 'Shut tenv 30)))
    (is (spec/conforms? 'Opened [:Opened 2] tenv))
    (is (not (spec/conforms? 'Opened [:Shut 2] tenv)))))

(deftest a-step-between-constructors-is-checked
  (let [ok (spec/check 'writ.spec-demo.door-spec {:seed 42})
        bad (spec/check 'writ.spec-demo.door-spec {:seed 42 :target 'writ.spec-demo.door-ajar})]
    (is (:ok ok) (:message ok))
    (is (= :proved (:status (first (filter #(= 'door:opened:close-door (:law %)) (:laws ok))))))
    (is (not (:ok bad)))
    (is (str/includes? (:message bad) "close-door"))))

(deftest a-refinement-of-the-same-name-wins
  (doseq [forms ['[(refine Shut [d (Tuple Keyword Nat)] (= :Shut (first d)))
                   (data Door (Opened Nat) (Shut Nat))]
                 '[(data Door (Opened Nat) (Shut Nat))
                   (refine Shut [d (Tuple Keyword Nat)] (= :Shut (first d)))]]]
    (let [rs (filter #(= 'Shut (:name %)) (:refines (apply spec-of forms)))]
      (is (= ['(Tuple Keyword Nat)] (map :base rs)) (pr-str forms)))))
