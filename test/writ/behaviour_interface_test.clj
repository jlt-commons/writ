(ns writ.behaviour-interface-test
  "A behaviour spec's interface: the shapes its :out promises, checked as
  laws; the ones writ infers where :out leaves them out; and an outer
  spec that composes a nested spec over that interface alone, relying on
  the nested spec's own check."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.interface :as iface]))

(def ^:private n (atom 0))

(defn- load-spec
  "A fresh spec namespace holding forms; its name."
  [& forms]
  (let [nm (symbol (str "writ.behaviour-interface-test.s" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph ~'ensures ~'at]]))
                 ~@forms)))
    nm))

(defn- entry [spec-ns] (require spec-ns) (get @spec/registry spec-ns))

(defn- laws [spec-ns] (bh/behaviour-laws spec-ns (entry spec-ns)))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- check [spec-ns] (spec/check spec-ns {:seed 42 :adequacy false}))

(defn- mentions? [form x] (boolean (some #(= x %) (tree-seq coll? seq form))))

;; --- the :out shapes, checked ---------------------------------------------------------

(deftest each-edge-to-an-outcome-carries-its-shape
  (testing "a law per edge to an outcome of the spec, over what reaches the step"
    (let [l (first (filter #(= 'onboarding:fetch-profile:found:out (:name %)) (laws 'writ.spec-demo.onboarding-spec)))]
      (is (= '[in {:request {:user-id Int, :token String}}] (second (:prop l))))
      (is (mentions? (:prop l) '(string? (get (get (nth out 1) :profile) :email))))))
  (testing "a shape that says nothing makes no law"
    (is (not-any? #(str/ends-with? (str (:name %)) ":out") (laws 'writ.spec-demo.front-desk-spec))))
  (testing "they hold where the code keeps the promise"
    (let [r (check 'writ.spec-demo.onboarding-spec)]
      (is (:ok r) (:message r))
      (is (= :proved (:status (law r 'onboarding:fetch-profile:found:out))) (:message r)))))

(deftest a-broken-promise-fails
  (let [r (check 'writ.spec-demo.badge-spec)]
    (is (not (:ok r)))
    (is (= :failed (:status (law r 'badge:lookup:found:out))) (:message r))
    (is (str/includes? (:message r) "so it must have the shape the spec's :out gives :printed, {:name String, :number String}")
        (:message r))))

(deftest the-out-shapes-are-kernel-checked
  (let [r (spec/check 'writ.spec-demo.onboarding-spec {:seed 42 :adequacy false :kernel {}})
        outs (filter #(str/ends-with? (str (:law %)) ":out") (:laws r))]
    (is (= 4 (count outs)))
    (doseq [l outs]
      (is (= :kernel-checked (get-in l [:kernel :status])) (str (:law l) " " (get-in l [:kernel :detail]))))))

;; --- the interface, inferred ---------------------------------------------------------

(deftest an-interface-left-out-is-inferred
  (let [e (entry 'writ.spec-demo.cloakroom-spec)]
    (testing "its outcomes are the ones its edges reach"
      (is (= [:turned-away :done] (bgraph/outs-of e))))
    (testing "each shape is what the edges to it carry, Any where the code does not say"
      (is (= {:turned-away {:shape 'Any :derived? true}
              :done {:shape '{:ticket String, :coat String, :tip Int} :derived? true}}
             (into {} (bh/interface-shapes (#'bh/law-ctx e))))))
    (testing "and the code is held to it"
      (let [r (check 'writ.spec-demo.cloakroom-spec)]
        (is (:ok r) (:message r))
        (is (= :tested (:status (law r 'cloakroom:tag-coat:tagged:out))) (:message r))))
    (testing "the plan shows it, and says where it could not be inferred"
      (let [p (spec/plan 'writ.spec-demo.cloakroom-spec)]
        (is (str/includes? p "out, its outcomes the ones the edges reach") p)
        (is (re-find #":done +\{:ticket String, :coat String, :tip Int\}, inferred from the code" p) p)
        (is (re-find #":turned-away +Any, not inferred: writ cannot tell from the code what reaches it" p) p)))))

(deftest out-may-name-outcomes-alone
  (let [s (load-spec '(spec writ.spec-demo.cloakroom {:in {:coat String, :tip Int} :out [:done :turned-away]})
                     '(graph take-coat {:hung tag-coat, :refused :turned-away}
                             tag-coat  {:tagged :done}))
        e (entry s)]
    (is (= {:done nil :turned-away nil} (:out e)))
    (is (= [:done :turned-away] (bgraph/outs-of e)))
    (is (= '{:ticket String, :coat String, :tip Int}
           (:shape (:done (bh/interface-shapes (#'bh/law-ctx e))))))
    (testing "an outcome no edge reaches is still an error"
      (is (re-find #"no edge reaches :gone"
                   (str (:error (:static (spec/check (load-spec '(spec writ.spec-demo.cloakroom
                                                                  {:in {:coat String, :tip Int} :out {:done nil :turned-away nil :gone nil}})
                                                               '(graph take-coat {:hung tag-coat, :refused :turned-away}
                                                                       tag-coat  {:tagged :done}))
                                                    {:seed 42 :prove false :trials 5 :adequacy false})))))))))

;; --- an outer spec relies on a nested spec's interface alone -------------------------

(deftest the-steps-after-a-nested-spec-range-over-its-interface
  (let [l (first (filter #(= 'enrol:seat (:name %)) (laws 'writ.spec-demo.enrol-spec)))]
    (is (nil? (:walked l)))
    (is (= '[onboarding__done {:profile {:email String, :name String}}] (second (:prop l))))
    (is (= '#{writ.spec-demo.onboarding} (:relies l)))
    (testing "never the nested spec's code"
      (is (not-any? #(mentions? (:prop l) %) '[parse-request validate-session fetch-profile]))))
  (testing "nor the code before it"
    (is (empty? (bh/reach-notes (entry 'writ.spec-demo.enrol-spec))))))

(deftest a-nested-spec-that-breaks-its-promise-fails-the-outer-spec
  (let [r (check 'writ.spec-demo.badge-desk-spec)]
    (is (not (:ok r)) (:message r))
    (testing "its own laws hold over the interface"
      (is (= :tested (:status (law r 'badge-desk:hand-over:handed:out))) (:message r)))
    (testing "but they rest on badge's check, which fails"
      (is (= [{:spec 'writ.spec-demo.badge-spec :target 'writ.spec-demo.badge :ok false
               :laws '[badge-desk:hand-over badge-desk:hand-over:handed badge-desk:hand-over:handed:out
                       badge-desk:writ.spec-demo.badge:refused:out]}]
             (map #(dissoc % :interface) (:interfaces r))))
      (is (= '[writ.spec-demo.badge] (:relies (law r 'badge-desk:hand-over))))
      (is (str/includes? (:message r) "relies on the interface of writ.spec-demo.badge, which writ.spec-demo.badge-spec checks: it FAILS")
          (:message r))
      (is (str/includes? (:message r) "the spec relies on the interface of writ.spec-demo.badge") (:message r))
      (is (str/includes? (:message r) "law `badge:lookup:found:out` fails") (:message r)))))

(deftest a-nested-spec-that-keeps-its-promise-is-reported
  (let [r (check 'writ.spec-demo.enrol-spec)]
    (is (:ok r) (:message r))
    (is (= [true] (map :ok (:interfaces r))))
    (is (str/includes? (:message r) "relies on the interface of writ.spec-demo.onboarding, which writ.spec-demo.onboarding-spec checks: it passes")
        (:message r))))

(deftest the-diagram-draws-a-derived-interface
  (let [m (spec/mermaid 'writ.spec-demo.cloakroom-spec)]
    (is (str/includes? m "state \":done\" as out_done") m)
    (is (str/includes? m "out_turned_away --> [*]") m)))

(deftest a-collection-of-anything-tests-only-its-kind
  ;; (Set Any) once read as (and (set? v) nil): an induction over a state with such a
  ;; field found every state a counterexample
  (doseq [[t v] '[[(Set Any) #{1 :a}] [(Vec Any) [1 :a]] [(List Any) (1 :a)] [(Map Any Any) {1 :a}]
                  [{:m (Set Any) :n Int} {:m #{[:x 1]} :n 2}]]]
    (let [f (iface/shape-test 'no.such-spec t (list 'quote v))]
      (is (not (mentions? f nil)) (pr-str t f))
      (is (true? (eval f)) (pr-str t f)))))
