(ns writ.state-search-test
  "The breadth-first search a model checker runs: Veil's state constraints, depth bound,
  initial states and metrics, over small systems given as moves."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec.state-search :as ss]))

(defn- counter-moves
  "quint's counter.qnt: n' = n + 1, forever."
  [s n]
  [{:ps [{:kind :step :step s :v (inc n)}] :to [s (inc n)]}])

(deftest a-state-constraint-bounds-the-states-explored
  (testing "counter.qnt within belowFive: the five states n < 5, all explored"
    (let [r (ss/search {:entry 'step :x 0 :moves counter-moves :wait? (constantly false)
                        :constraint (fn [_ n] (< n 5)) :graph? true})]
      (is (= :holds (:verdict r)))
      (is (= 5 (:states r)))
      (is (= 1 (get-in r [:stats :constrained])))
      (is (= #{0 1 2 3 4} (set (map second (vals (get-in r [:graph :nodes]))))))))
  (testing "a start the constraint is false of is not explored"
    (let [r (ss/search {:entry 'step :x 7 :moves counter-moves :wait? (constantly false)
                        :constraint (fn [_ n] (< n 5))})]
      (is (= 0 (:states r))))))

(deftest the-depth-bound-says-it-cut-the-search
  (let [r (ss/search {:entry 'step :x 0 :moves counter-moves :wait? (constantly false)
                      :max-steps 3 :graph? true})]
    (is (= :holds (:verdict r)))
    (is (:bounded r) "states past the bound were not explored")
    (is (= 4 (:states r)) "the start and three moves")
    (is (= 3 (get-in r [:graph :depth [ 'step 3 nil]]))))
  (testing "a bound the state space lies within is not reported"
    (let [r (ss/search {:entry 'step :x 0 :moves counter-moves :wait? (constantly false)
                        :max-steps 10 :constraint (fn [_ n] (< n 5))})]
      (is (not (:bounded r))))))

(deftest a-goal-gives-the-shortest-run
  (let [r (ss/search {:starts [['step 0] ['step 10]] :moves counter-moves :wait? (constantly false)
                      :goal (fn [_ n _] (= n 12))})]
    (is (= :found (:verdict r)))
    (is (= [10 11 12] (map :v (:positions r))) "from the start nearest to it")))

(deftest states-are-told-apart-by-their-key
  (let [moves (fn [s v] (if (< (count v) 2) [{:ps [] :to [s (conj v 0)]} {:ps [] :to [s (into [0] v)]}] []))
        by-value (ss/search {:entry 's :x [] :moves moves :wait? (constantly false)})
        by-type (ss/search {:entry 's :x '() :moves (fn [s v] (if (< (count v) 1) [{:ps [] :to [s (vec (cons 0 v))]} {:ps [] :to [s (cons 0 v)]}] []))
                            :wait? (constantly false) :key (fn [v] [(vector? v) v])})]
    (is (= 3 (:states by-value)))
    (testing "a vector and a list Clojure holds equal are two states under a key that tells them apart"
      (is (= 3 (:states by-type))))))

(deftest metrics-are-veils
  (let [r (ss/search {:entry 'step :x 0 :moves counter-moves :wait? (constantly false)
                      :constraint (fn [_ n] (< n 5))})]
    (is (= {:distinct-states 5 :states-found 6 :diameter 4 :constrained 1} (:stats r)))))

(deftest states-are-explored-in-the-order-of-the-moves-that-reach-them
  ;; with more than 8 new states from one, they were queued in their keys' hash order (an
  ;; array map turned hash map), so which of two shortest runs a goal search found hung on
  ;; the hashes; and a state two moves reach is reached by the first of them
  (let [succ (vec (range 100 88 -1))
        moves (fn [s n] (if (zero? n)
                          (vec (concat (for [m succ] {:ps [{:kind :step :step s :v m :by m}] :to [s m]})
                                       [{:ps [{:kind :step :step s :v 100 :by :again}] :to [s 100]}]))
                          []))
        r (ss/search {:entry 'step :x 0 :moves moves :wait? (constantly false) :graph? true :all-moves? true})
        g (:graph r)]
    (is (= (cons 0 succ) (map second (:order g))))
    (is (= 100 (:by (first (get-in g [:succs ['step 0 nil] ['step 100 nil]])))))))

;; --- the work budget (writ-c7d.89) ------------------------------------------------------

(defn- wide-moves
  "From n, fifty moves, one to each of n+1 .. n+50: a wide, endless state space."
  [s n]
  (vec (for [k (range 1 51)] {:ps [{:kind :step :step s :v (+ n k)}] :to [s (+ n k)]})))

(deftest a-search-past-its-heartbeats-is-open-not-a-pass
  (let [r (ss/search {:entry 'step :x 0 :moves wide-moves :wait? (constantly false)
                      :max-heartbeats 500 :max-states 1000000})]
    (is (= :open (:verdict r)) "a search the budget cut short decides nothing")
    (is (= :heartbeats (:limit r)))
    (is (re-find #"500 heartbeats" (:why r)) (:why r))
    (is (< (get-in r [:stats :states-found]) 600) "it stopped near the budget"))
  (testing "a deadlock past the budget is not reported as none"
    (let [moves (fn [s n] (if (< n 3000) (wide-moves s n) []))
          r (ss/search {:entry 'wait :x 0 :moves moves :wait? #{'wait} :max-heartbeats 1000})]
      (is (= :open (:verdict r)))))
  (testing "a search within its budget is decided as before"
    (let [r (ss/search {:entry 'step :x 0 :moves counter-moves :wait? (constantly false)
                        :constraint (fn [_ n] (< n 5)) :max-heartbeats 500})]
      (is (= :holds (:verdict r))))))

(deftest a-laws-searches-share-its-budget
  ;; with-budget is the scope a law's trials run in: what one search spends the next has
  ;; not.  Each search here spends 200, a state and a move for each of n < 100
  (ss/with-budget {:max-heartbeats 500}
    (fn []
      (let [small (fn [] (ss/search {:entry 'step :x 0 :moves counter-moves :wait? (constantly false)
                                     :constraint (fn [_ n] (< n 100))}))]
        (is (= :holds (:verdict (small))))
        (is (= :holds (:verdict (small))))
        (let [r (small)]
          (is (= :open (:verdict r)) "the third finds the law's budget spent")
          (is (= :heartbeats (:limit r))))))))

(deftest a-search-past-its-time-limit-is-open
  (let [r (ss/search {:entry 'step :x 0 :moves (fn [s n] (Thread/sleep 2) (wide-moves s n))
                      :wait? (constantly false) :timeout-ms 50 :max-states 1000000})]
    (is (= :open (:verdict r)))
    (is (= :wall-clock (:limit r)))))

(defn- toggle-moves
  "A flag that flips, the state rebuilt each move, a NaN under another key carried along."
  [s m]
  [{:ps [{:kind :step :step s :v m}] :to [s (assoc (dissoc m :on) :on (not (:on m)))]}])

(deftest a-state-that-holds-a-nan-is-seen-again
  ;; writ-c7d.102: a NaN is not = to itself, so a state rebuilt with one in it was never the
  ;; state already seen, and the search ran on to its budget
  (let [r (ss/search {:entry 'step :x {:on false :z ##NaN} :moves toggle-moves :wait? (constantly false)})]
    (is (= :holds (:verdict r)))
    (is (= 2 (:states r)))))
