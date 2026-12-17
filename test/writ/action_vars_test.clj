(ns writ.action-vars-test
  "Action properties, [][A]_v, of a spec with vars: A and the view read the vars before
  and after a step, the search keeps them in its states, the induction carries them in
  the state of its transition system, and the model check's certificate ranges over
  them."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.action :as action]
            [writ.spec.action-live-model :as alm]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-forms :as forms]
            [writ.spec.model-check :as mc]
            [writ.spec.model-search :as ms]
            [writ.trace :as trace]
            writ.spec-demo.action-tally
            writ.spec-demo.action-tally-spec
            writ.spec-demo.action-tally-mc-spec))

(use-fixtures :once core-support/isolated-session)

(def ^:private tally "writ.spec-demo.action-tally-spec")
(def ^:private tally-mc "writ.spec-demo.action-tally-mc-spec")

(defn- check
  ([s] (check s {}))
  ([s opts] (spec/check (symbol s) (merge {:seed 42 :adequacy false :cache false} opts))))

(defn- temporal [r nm] (first (filter #(= nm (:property %)) (:temporals r))))

(deftest the-forms
  (is (= '(fn [s t v w] true)
         (get-in (forms/parse-temporal 'p '(always-action (fn [s t v w] true) :keep (fn [s v] v)) []) [:formula :act])))
  (doseq [f '[(always-action (fn [s t v] true)) (always-action ok? :keep (fn [s v w] s))]]
    (is (thrown? Exception (forms/parse-temporal 'p f [])))))

(deftest what-a-step-over-vars-meets
  (let [ok (action/step-ok-fn {:act '(fn [s t v w] (<= (:total v) (:total w))) :keep '(fn [s v] (:total v))} #(eval %))]
    (is (ok '[tick {:n 2} {:total 0}] '[tick {:n 1} {:total 2}]))
    (is (not (ok '[tick {:n 2} {:total 2}] '[tick {:n 1} {:total 0}])))
    (testing "a step that keeps the view is a stutter"
      (is (ok '[tick {:n 2} {:total 2}] '[tick {:n 9} {:total 2}]))))
  (testing "with no view, a step that changes only the vars is no stutter"
    (let [ok (action/step-ok-fn {:act '(fn [s t] false)} #(eval %))]
      (is (ok '[tick {:n 1} {:total 0}] '[tick {:n 1} {:total 0}]))
      (is (not (ok '[tick {:n 1} {:total 0}] '[tick {:n 1} {:total 2}]))))))

(deftest a-spec-with-vars-is-built
  (let [e (get @spec/registry (symbol tally))]
    (is (= [] (lv/errors e)))
    (testing "every temporal kind, a state predicate reading the vars or not (writ-c7d.24)"
      (let [p (forms/parse-temporal 'ever '(eventually (fn [s] (zero? (:n s)))) [])
            q (forms/parse-temporal 'zero '(eventually (fn [s v] (zero? (:total v)))) [])]
        (is (= [] (lv/errors (update e :behaviour-temporals conj p q))))))
    (testing "an action property that reads the vars in a spec without them"
      (let [p (forms/parse-temporal 'rises '(always-action (fn [s t v w] true)) [])]
        (is (some #(re-find #"reads the vars" %)
                  (lv/errors (-> e (assoc :behaviour-vars []) (assoc :behaviour-temporals [p])))))))))

(deftest the-search-keeps-the-vars
  (is (= :holds (:verdict (lv/search tally "total-rises" {:n 3} 20 {}))))
  (let [r (lv/search tally "total-frozen-violated" {:n 3} 20 {})
        t (lv/lasso-trace tally "total-frozen-violated" {:n 3} 20)]
    (is (= :violated (:verdict r)))
    (is (= [] (trace/problems t)))
    (is (= '[total] (:vars t)))
    (is (= [0 2] (map #(get-in t [:meta :breaks :vars % :total]) [:before :after])))))

(deftest proved-by-induction-with-the-vars-in-the-state
  (let [r (check tally {:kernel true})
        p (temporal r 'total-rises)]
    (is (= :proved (:verdict p)) (str (:reasons p)))
    (is (= :induction (:route p)))
    (testing "each law ranges over the vars' shapes and is kernel-checked over the model of the atom"
      (is (= 8 (count (:obligations p))))
      (is (every? #(= :kernel-checked (:kernel %)) (:obligations p))))
    (is (= :kernel-checked (get-in p [:kernel :status])))
    (testing "without the kernel the laws over the vars are tested: tested, not proved"
      (is (= :tested (:verdict (temporal (check tally) 'total-rises)))))
    (is (= :violated (:verdict (temporal r 'total-frozen-violated))))))

(deftest the-model-check-over-the-vars
  (let [r (check tally-mc {:kernel true})
        p (temporal r 'total-rises)
        bad (temporal r 'total-frozen-violated)]
    (is (= :proved (:verdict p)) (str (:reasons p)))
    (is (= :model-check (:route p)))
    (is (= :kernel-checked (get-in p [:kernel :status])))
    (is (= :violated (:verdict bad)))
    (is (= [] (trace/problems (:trace bad))))
    (let [{:keys [before after]} (get-in bad [:trace :meta :breaks :vars])]
      (is (< (:total before) (:total after))))))

(deftest the-model-check's-search-follows-the-code
  ;; regression: the search was kept per spec alone, so after a step was redefined the
  ;; model check, and a temporal search sharing its graph, read the old code's states
  (let [e (get @spec/registry (symbol tally-mc))
        g (mc/search tally-mc e)
        v #'writ.spec-demo.action-tally/tick
        f @v]
    (is (identical? g (mc/search tally-mc e)))
    (is (= :model-check (:shared (lv/search tally-mc "total-frozen-violated" {:n 2} 30 {}))))
    (try
      (alter-var-root v (constantly (fn [{:keys [n] :as s}] (if (pos? n) [:more (update s :n dec)] [:stop s]))))
      (let [g' (mc/search tally-mc e)]
        (is (not (identical? g g')))
        (is (every? #(zero? (get-in % [:vars :total])) (:states g')))
        (let [r (lv/search tally-mc "total-frozen-violated" {:n 2} 31 {})]
          (is (= :holds (:verdict r)))
          (is (= :model-check (:shared r)))))
      (finally (alter-var-root v (constantly f))))))

(deftest a-check-searches-its-model-once
  ;; regression (writ-c7d.63): the search was keyed on the target's fns as they are, and a
  ;; check wraps them anew in each phase (instrument), so it searched about four times
  (let [n (atom 0)
        explore ms/explore]
    (with-redefs [ms/explore (fn [& a] (swap! n inc) (apply explore a))]
      (check tally-mc))
    (is (= 1 @n))))

(deftest every-move-of-the-model-check's-search-is-a-move
  ;; regression: action-live-model read the graph's :edges, one per pair of states, so of
  ;; a step's code and an event that reach the same next state only one was a move, and a
  ;; fairness on the other was judged never taken
  (let [to {:kind :step :step 'b :v 1}
        g {:states [{:id 0 :step 'a :value 0} {:id 1 :step 'b :value 1}] :init [0] :vars []
           :moves [[{:to 1 :ps [{:kind :outcome :step 'a :outcome :x :v 1} to]}
                    {:to 1 :ps [{:kind :outcome :step 'a :outcome :e :env true :v 1} to]}]
                   []]}]
    (is (= '[[:step a] [:event a :e nil]] (mapv :label (get (:succ (alm/state-graph g)) '[a 0]))))
    (testing "and the vars ride on each node and position"
      (let [g (-> g (assoc :vars '[total]) (assoc-in [:states 0 :vars] {:total 0}) (assoc-in [:states 1 :vars] {:total 2}))
            {:keys [succ]} (lv/model-graph g [0])]
        (is (= '[b 1 {:total 2}] (:to (first (get succ '[a 0 {:total 0}])))))
        (is (= 2 (get (last (:ps (first (get succ '[a 0 {:total 0}])))) 'total)))))))
