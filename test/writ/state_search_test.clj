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
