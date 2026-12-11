(ns writ.type-graph-steps-test
  "A graph of types says what its steps do beyond their anns with the
  step forms: `when` a guard, `changes` a frame and `by` the roles that
  may take a step, each naming the step by its fn, or [State fn] for the
  ann that steps from State.  They make the edges the ann options made,
  so the laws are the same."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.spec :as spec]
            [writ.graph-util :refer [graph-of graph-error]]))

(def ^:private account
  ['(refine Open [a (Tuple Keyword Nat)] (= :Open (first a)))
   '(refine Closed [a (Tuple Keyword Nat)] (= :Closed (first a)))])

(def ^:private lights
  ['(refine Green [l (Tuple Keyword Nat)] (= :Green (first l)))
   '(refine Yellow [l (Tuple Keyword Nat)] (= :Yellow (first l)))
   '(refine Red [l (Tuple Keyword Nat)] (= :Red (first l)))])

(deftest when-is-a-guard-on-the-step
  (let [g '(fn [a amt] (<= amt (second a)))]
    (testing "after the ann"
      (let [[_ m] (apply graph-of (concat account ['(ann withdraw [Open Nat -> Open]) (list 'when 'withdraw g)]))]
        (is (= {:to #{:open} :when g} (get-in m [:edges :open '[withdraw Nat]])))))
    (testing "before the ann"
      (let [[_ m] (apply graph-of (concat account [(list 'when 'withdraw g) '(ann withdraw [Open Nat -> Open])]))]
        (is (= {:to #{:open} :when g} (get-in m [:edges :open '[withdraw Nat]])))))))

(deftest a-step-from-one-state-is-named-state-and-fn
  (let [[_ m] (apply graph-of (concat lights
                                      '[(ann stop [Green Nat -> Red])
                                        (ann stop [Yellow Nat -> Red])
                                        (when [Green stop] (fn [l n] (pos? n)) :else Yellow)]))]
    (is (= {:to #{:red} :when '(fn [l n] (pos? n)) :else :yellow} (get-in m [:edges :green '[stop Nat]])))
    (is (= #{:red} (get-in m [:edges :yellow '[stop Nat]])) "the other ann is left as it is")))

(deftest a-guard-per-target-is-a-step-of-cases
  (let [[_ m] (graph-of '(refine Account [a {:status Keyword, :balance Nat, :fee Nat}] true)
                        '(refine Open [a Account] (= :open (:status a)))
                        '(refine Overdrawn [a Account] (= :overdrawn (:status a)))
                        '(ann withdraw [Open Nat -> (Or Open Overdrawn)])
                        '(when withdraw {Open (fn [a n] (<= n (:balance a))), Overdrawn (fn [a n] (< (:balance a) n))})
                        '(changes withdraw {Open [:balance], Overdrawn [:status :fee]}))]
    (is (= [{:when '(fn [a n] (<= n (:balance a))) :to #{:open} :changes [:balance]}
            {:when '(fn [a n] (< (:balance a) n)) :to #{:overdrawn} :changes [:status :fee]}]
           (get-in m [:edges :open '[withdraw Nat]])))))

(deftest one-frame-goes-to-every-case
  (let [[_ m] (graph-of '(refine Account [a {:status Keyword, :balance Nat}] true)
                        '(refine Open [a Account] (= :open (:status a)))
                        '(refine Shut [a Account] (= :shut (:status a)))
                        '(ann pay [Open Nat -> (Or Open Shut)])
                        '(when pay {Open (fn [a n] (pos? n)), Shut (fn [a n] (zero? n))})
                        '(changes pay [:balance :status]))]
    (is (every? #(= [:balance :status] (:changes %)) (get-in m [:edges :open '[pay Nat]])))))

(deftest changes-is-a-frame-on-the-step
  (let [[_ m] (graph-of '(refine Member [m {:points Nat, :nick String}] true)
                        '(refine Fresh [m Member] (zero? (:points m)))
                        '(refine Active [m Member] (pos? (:points m)))
                        '(ann award [Fresh Pos -> Active])
                        '(changes award [:points]))]
    (is (= {:to #{:active} :changes [:points]} (get-in m [:edges :fresh '[award Pos]])))))

(deftest by-is-who-may-take-the-step
  (let [[_ m] (graph-of '(refine User [u {:id Nat, :role Keyword}] true)
                        '(refine Open [v (Tuple Keyword Nat)] (= :Open (first v)))
                        '(ann close [Open User -> Open])
                        '(by close #{:owner})
                        '(graph {:actors {:type User :role :role}}))]
    (is (= '(fn [by%0 by%1] (contains? #{:owner} (get by%1 :role)))
           (get-in m [:edges :open '[close User] :when])))))

(deftest the-step-forms-are-checked
  (testing "a step no ann gives"
    (is (str/includes? (str (apply graph-error (concat account '[(when nope (fn [a] true))])))
                       "`when nope` names no step of the graph")))
  (testing "the guard takes the fn's arguments"
    (is (str/includes? (str (apply graph-error (concat account '[(ann withdraw [Open Nat -> Open])
                                                                 (when withdraw (fn [a] true))])))
                       "takes the fn's 2 argument(s)")))
  (testing "a frame per target needs a guard per target"
    (is (str/includes? (str (apply graph-error (concat account '[(ann f [Open -> Open]) (changes f {Open [:x]})])))
                       "a frame per target needs the step's cases")))
  (testing "one guard per step"
    (is (str/includes? (str (apply graph-error (concat account '[(ann f [Open -> Open])
                                                                 (when f (fn [a] true))
                                                                 (when f (fn [a] false))])))
                       "has two `when`s")))
  (testing ":else needs a state or :keep"
    (is (str/includes? (str (apply graph-error (concat account '[(ann f [Open -> Open]) (when f (fn [a] true) :else 3)])))
                       ":else")))
  (testing "a target the ann does not give"
    (is (str/includes? (str (apply graph-error (concat account '[(ann f [Open -> Open]) (when f {Closed (fn [a] true)})])))
                       "Closed, which `f` does not land in"))))

(deftest ann-step-options-are-retired
  (doseq [o [{:when '(fn [a] true)} {:changes [:x]} {:by #{:x}} {:tested "why"} {:cases []} {:else :keep}]]
    (let [msg (str (apply graph-error (concat account [(list 'ann 'f '[Open -> Open] o)])))]
      (is (str/includes? msg "docs/migrating-to-behaviour-graphs.md") (pr-str o)))))

(deftest when-is-still-clojure-s-elsewhere
  (is (= 1 (when true 1)))
  (is (nil? (graph-error '(def x? true) '(when x? (def y 1))))))
