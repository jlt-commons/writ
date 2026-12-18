(ns writ.action-live-test
  "□◇⟨A⟩_v (writ.spec.action-live): the form, what a step takes, the search's
  counterexample (a fair lasso whose loop takes no ⟨A⟩_v step), and the proofs by a rank
  of it and of the ◇□[A]_v premise forms, each :proved only when every obligation, the
  routing and the kernel's check of the composition are."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.action-live :as al]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-forms :as forms]
            [writ.trace :as trace]
            writ.spec-demo.action-notes-spec
            writ.spec-demo.action-notes-machine-spec
            writ.spec-demo.action-rare-reset-spec
            writ.spec-demo.split-tally-premise-spec))

(use-fixtures :once core-support/isolated-session)

(defn- check [s] (spec/check s {:seed 42 :adequacy false :cache false}))

(defn- temporal [r nm] (first (filter #(= nm (:property %)) (:temporals r))))

(deftest the-forms
  (doseq [f '[(infinitely-often (must-change (fn [s t] true) [:x]))
              (always (eventually (must-change (fn [s t] true) [:x])))]]
    (is (= {:kind :action-recurrent :act '(fn [s t] true) :keep [:x]} (:formula (forms/parse-temporal 'p f [])))))
  (is (= {:kind :action-recurrent :act 'ok?} (:formula (forms/parse-temporal 'p '(infinitely-often (must-change ok?)) []))))
  (is (= '(fn [s] (:x s)) (get-in (forms/parse-temporal 'p '(infinitely-often (must-change ok? (fn [s] (:x s)))) [])
                                  [:formula :keep])))
  (testing "a rank and :via are taken"
    (is (= '(fn [s] 0) (:rank (forms/parse-temporal 'p '(infinitely-often (must-change ok?)) [:rank '(fn [s] 0) :via :tick])))))
  (testing "and a rank for the ◇□[A]_v premise forms"
    (is (= '(fn [s] 0) (:rank (forms/parse-temporal 'p '(=> (eventually (always-action ok?)) (eventually (fn [s] true)))
                                                    [:rank '(fn [s] 0)])))))
  (doseq [[why f opts] [["an action of one state" '(infinitely-often (must-change (fn [s] true))) []]
                        ["a view of no keys" '(infinitely-often (must-change ok? [])) []]
                        ["a view and more" '(infinitely-often (must-change ok? [:x] [:y])) []]
                        ["no action" '(infinitely-often (must-change)) []]
                        ["once, not infinitely often" '(eventually (must-change ok?)) []]
                        ["always, a step formula as a state's" '(always (must-change ok?)) []]
                        ["a premise concluding it" '(=> (eventually (always-action ok?)) (infinitely-often (must-change ok?))) []]
                        ["a region of states" '(infinitely-often (must-change ok?)) [:rank '(fn [s] 0) :within '(fn [s] true)]]]]
    (testing why
      (is (thrown? Exception (forms/parse-temporal 'p f opts))))))

(deftest what-a-step-takes
  (let [goal (al/goal-fn {:act '(fn [s t] (> (:x t) (:x s))) :keep [:x]} #(eval %))
        whole (al/goal-fn {:act '(fn [s t] true)} #(eval %))
        thrower (al/goal-fn {:act '(fn [s t] (/ 1 0))} #(eval %))]
    (is (goal '[a {:x 1}] '[a {:x 2}]))
    (testing "A false" (is (not (goal '[a {:x 2}] '[a {:x 1}]))))
    (testing "the view as it was: no ⟨A⟩_v step" (is (not (goal '[a {:x 1 :y 1}] '[b {:x 1 :y 2}]))))
    (testing "with no view, the whole state" (is (whole '[a {:x 1}] '[b {:x 1}])) (is (not (whole '[a {:x 1}] '[a {:x 1}]))))
    (testing "A throwing takes no step" (is (not (thrower '[a {:x 1}] '[a {:x 2}]))))
    (testing "a view that holds a NaN as it was has not changed (writ-c7d.120)"
      (is (not (whole ['a {:x 1 :z ##NaN}] ['a {:x 1 :z ##NaN}])))
      (is (not (goal ['a {:x 1}] ['a {:x ##NaN}])) "A false of a NaN")
      (is (whole ['a {:x 1 :z ##NaN}] ['a {:x 2 :z ##NaN}])))))

(def ^:private notes "writ.spec-demo.action-notes-spec")

(deftest the-search
  (let [x {:x 0 :safe true}]
    (testing "machineInfinitelyOften holds under Machine's weak fairness"
      (is (= :holds (:verdict (lv/search notes "machine-infinitely-often" x 20 {})))))
    (testing "without it, World runs and the behaviour stutters unsafe: a lasso whose loop takes no Machine step"
      (let [t (lv/lasso-trace notes "machine-infinitely-often-violated" x 20)]
        (is (= [] (trace/problems t)))
        (is (= :lasso (get-in t [:meta :kind])))
        (is (= [:begin :world] (keep :outcome (:states t))))
        (is (= {:x 0 :safe false} (:value (nth (:states t) (:loop t)))))))))

(deftest the-search-on-the-view
  (let [s "writ.spec-demo.action-notes-machine-spec"
        x {:x 0 :safe true}]
    (testing "Machine's steps change x, so under its fairness ⟨Machine⟩_x recurs"
      (is (= :holds (:verdict (lv/search s "machine-changes-x" x 20 {})))))
    (testing "Machine keeps safe true, so ⟨Machine⟩_safe need not recur: a fair loop of Machine steps"
      (is (= :violated (:verdict (lv/search s "machine-changes-safe-violated" x 20 {})))))
    (testing "World's fairness forces no Machine step"
      (is (= :violated (:verdict (lv/search s "machine-under-world-violated" x 20 {})))))))

(deftest proved-by-a-rank
  (let [r (check 'writ.spec-demo.action-notes-machine-spec)
        t (temporal r 'machine-changes-x)]
    (testing "□◇⟨Machine⟩_x by rank 0: every Machine step is one"
      (is (= :proved (:verdict t)) (:text t))
      (is (= :kernel-checked (get-in t [:kernel :status])))
      (is (re-find #"recurrent_statement|WritActLive" (str (:kernel t)))))
    (testing "a broken one is violated"
      (is (= :violated (:verdict (temporal r 'machine-changes-safe-violated)))))
    (testing "a rank World's fair steps do not lower: its obligation fails, and the search's lasso breaks it"
      (let [t (temporal r 'machine-under-world-ranked-violated)]
        (is (= :violated (:verdict t)))
        (is (some #(re-find #"fair:.* fails" %) (:reasons t)) (:text t))))))

(deftest proved-past-a-first-wait-step
  ;; actionProperties.qnt's machineInfinitelyOften with quint's init: Machine is not
  ;; enabled at init, which :begin leaves under its own weak fairness (writ-c7d.58)
  (let [r (check 'writ.spec-demo.action-notes-spec)
        t (temporal r 'machine-infinitely-often)]
    (is (= :proved (:verdict t)) (:text t))
    (is (= :kernel-checked (get-in t [:kernel :status])))
    (is (some #(re-find #"entry-enabled:init$" (str (:law %))) (:obligations t)))
    (is (not-any? #(re-find #"enabled:init$|(rank|fair):init:" (str (:law %)))
                  (remove #(re-find #"entry-enabled" (str (:law %))) (:obligations t))))
    (testing "without Machine's fairness it is still broken"
      (is (= :violated (:verdict (temporal r 'machine-infinitely-often-violated)))))))

(deftest the-premise-proved-by-a-rank
  (let [r (check 'writ.spec-demo.action-rare-reset-spec)]
    (testing "◇□[Reset ⇒ x' = x]_x → ◇(x = 3), with Inc's fairness, by rank 3 - x over the steps that meet it"
      (let [t (temporal r 'reaches-three)]
        (is (= :proved (:verdict t)) (:text t))
        (is (= :kernel-checked (get-in t [:kernel :status])))))
    (testing "→ □◇(x = 3) the same way"
      (let [t (temporal r 'three-recurs)]
        (is (= :proved (:verdict t)) (:text t))))
    (testing "without the premise, Reset may undo every Inc: a fair lasso, and no proof"
      (is (= :violated (:verdict (temporal r 'reaches-three-without-premise-violated)))))))

(deftest the-model-check's-search
  (let [r (check 'writ.spec-demo.action-notes-machine-spec)]
    (testing "every property is searched over the model check's 6 states too"
      (is (every? #(= 6 (:model-states %)) (:temporals r))))
    (testing "with no rank, a search that found no lasso leaves it tested"
      (let [t (temporal r 'machine-changes-x-searched)]
        (is (= :tested (:verdict t)))
        (is (some #(re-find #"no fair lasso among the 6 states the model check reached" %) (:reasons t)))))
    (testing "a broken one carries the model check's lasso, which replays"
      (let [t (:trace (temporal r 'machine-changes-safe-violated))]
        (is (= :model-check (get-in t [:meta :source])))
        (is (= :lasso (get-in t [:meta :kind])))
        (is (= [] (trace/problems t)))
        (is (= [:machine :machine :machine] (keep :outcome (:states t))))))))

(deftest a-premise-over-a-fork's-interleavings
  ;; writ-c7d.83: [A]_v at a fork's position reads the branch that moved last
  (let [r (spec/check 'writ.spec-demo.split-tally-premise-spec {:seed 42 :adequacy false :cache false :kernel {}})
        t (temporal r 'finishes-under-premise)]
    (is (= :proved (:verdict t)) (:text t))
    (is (= :kernel-checked (get-in t [:kernel :status])) (:text t))))
