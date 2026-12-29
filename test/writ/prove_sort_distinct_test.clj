(ns writ.prove-sort-distinct-test
  "Symbolic prover tests for sort, sort-by, distinct, set/ordered-seq order,
  aggregates over filters closing over maps, (apply <= / < ...), and reduce
  over sorted sequences (writ#220). Each feature has both positive laws that
  must be proved and negative/false laws that must NOT be proved."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove :as prover]))

(defn- nested
  "(forall [a A b B] body) as the prover takes it, one binder a forall."
  [[_ bs body]]
  (reduce (fn [acc [x t]] (list 'forall [x t] acc)) body (reverse (partition 2 bs))))

(defn- proved? [prop]
  (boolean (:proved (prover/prove-law {:prop (nested prop) :defs {} :tenv {} :target 'none :own {}
                                       :allow-vacuous true}))))

(deftest distinct-count-bounds-and-invariants
  (testing "bounds on (count (distinct v))"
    (is (proved? '(forall [v (Vec Int)] (<= 0 (count (distinct v))))))
    (is (proved? '(forall [v (Vec Int)] (<= (count (distinct v)) (count v)))))
    (is (proved? '(forall [v (Vec Int)] (=> (pos? (count v)) (<= 1 (count (distinct v)))))))
    (is (not (proved? '(forall [v (Vec Int)] (= (count v) (count (distinct v)))))))
    (is (not (proved? '(forall [v (Vec Int)] (=> (pos? (count v)) (= (count v) (count (distinct v)))))))))

  (testing "queue invariant: no member twice under conj, rest, remove"
    (is (proved? '(forall [v (Vec Int) x Int]
                    (=> (and (= (count v) (count (distinct v)))
                             (not (some #{x} v)))
                        (= (count (conj v x)) (count (distinct (conj v x))))))))
    (is (proved? '(forall [v (Vec Int)]
                    (=> (= (count v) (count (distinct v)))
                        (= (count (rest v)) (count (distinct (rest v))))))))
    (is (proved? '(forall [v (Vec Int) x Int]
                    (=> (= (count v) (count (distinct v)))
                        (= (count (remove #{x} v)) (count (distinct (remove #{x} v))))))))
    (is (not (proved? '(forall [v (Vec Int) x Int]
                         (=> (= (count v) (count (distinct v)))
                             (= (count (conj v x)) (count (distinct (conj v x)))))))))
    (is (not (proved? '(forall [v (Vec Int)]
                         (=> (= (count v) (count (distinct v)))
                             (not= (first v) (second v))))))))

  (testing "known-length vectors and map keys"
    (is (proved? '(forall [m (Map Nat Int)] (= (count (keys m)) (count (distinct (keys m)))))))
    (is (proved? '(forall [x Int y Int] (=> (not= x y) (= 2 (count (distinct [x y])))))))
    (is (proved? '(forall [x Int] (= [x] (vec (distinct [x x]))))))
    (is (not (proved? '(forall [x Int y Int] (= 2 (count (distinct [x y])))))))))

(deftest ordered-seq-and-set-order
  (testing "vec/first/rest/last over ordered filtered seqs"
    (is (proved? '(forall [x Int y Int] (= (vec (remove #{x} [x y])) (if (= x y) [] [y])))))
    (is (proved? '(forall [x Int] (= [] (vec (remove #{x} []))))))
    (is (proved? '(forall [x Int y Int] (=> (not= x y) (= y (first (remove #{x} [x y])))))))
    (is (proved? '(forall [v (Vec Int) x Int]
                    (=> (not (some #{x} v)) (= (vec (remove #{x} v)) v)))))
    (is (not (proved? '(forall [v (Vec Int) x Int] (= (vec (remove #{x} v)) v))))))

  (testing "set order stays unspecified unless sorted"
    (is (proved? '(forall [s (Set (Or 1 2 3))] (= (boolean (seq s)) (pos? (count s))))))
    (is (proved? '(forall [s (Set (Or 1 2))] (=> (= s #{1 2}) (= [1 2] (vec (sort s)))))))
    (is (not (proved? '(forall [s (Set (Or 1 2))] (=> (= s #{1 2}) (= 1 (first s)))))))
    (is (not (proved? '(forall [s (Set (Or 1 2))] (=> (= s #{1 2}) (= [1 2] (vec s)))))))))

(deftest aggregates-over-filters-closing-over-maps
  (testing "relational consistency of counts over filters closing over a map"
    (is (proved? '(forall [m (Map Nat {:status (Or :a :b) :owner Nat}) n (Map Nat Int)]
                    (= (count (filter (fn [v] (and (= :a (:status v)) (contains? n (:owner v)))) (vals m)))
                       (count (filter (fn [v] (and (= :a (:status v)) (contains? n (:owner v)))) (vals m)))))))
    (is (proved? '(forall [m (Map Nat {:status (Or :a :b) :owner Nat}) n (Map Nat Int) k Nat x Int]
                    (=> (contains? n k)
                        (= (count (filter (fn [v] (contains? n (:owner v))) (vals m)))
                           (count (filter (fn [v] (contains? (assoc n k x) (:owner v))) (vals m)))))))))
  (testing "soundness: adding a new key to the closed-over map may change the count"
    (is (not (proved? '(forall [m (Map Nat {:status (Or :a :b) :owner Nat}) n (Map Nat Int) k Nat x Int]
                         (= (count (filter (fn [v] (contains? n (:owner v))) (vals m)))
                            (count (filter (fn [v] (contains? (assoc n k x) (:owner v))) (vals m))))))))))

(deftest symbolic-sort-and-order-predicates
  (testing "sort over vectors of unknown length and map keys"
    (is (proved? '(forall [v (Vec Int)] (= (count v) (count (sort v))))))
    (is (proved? '(forall [v (Vec Int)] (or (empty? v) (apply <= (sort v))))))
    (is (proved? '(forall [m (Map Nat Int)] (= (count (keys m)) (count (sort (keys m)))))))
    (is (proved? '(forall [m (Map Nat Int)] (or (empty? m) (apply < (sort (keys m)))))))
    (is (proved? '(forall [m (Map Nat Int)] (every? (fn [k] (contains? m k)) (sort (keys m))))))
    (is (proved? '(forall [v (Vec Nat)] (=> (every? pos? v) (every? pos? (sort v))))))
    (is (proved? '(forall [x Int y Int] (apply <= (sort [x y])))))
    (is (proved? '(forall [v (Vec Int)] (=> (and (<= 2 (count v)) (apply < v)) (< (first v) (last v)))))))

  (testing "sort-by over filtered map vals"
    (is (proved? '(forall [m (Map Nat {:k Int :v Int})]
                    (let [xs (map :k (sort-by :k (vals m)))]
                      (or (empty? xs) (apply <= xs)))))))

  (testing "soundness: false sortedness and strict-inequality laws must not be proved"
    (is (not (proved? '(forall [v (Vec Int)] (or (empty? v) (apply < (sort v)))))))
    (is (not (proved? '(forall [v (Vec Int)] (or (empty? v) (apply <= v))))))
    (is (not (proved? '(forall [v (Vec Int)] (= v (sort v))))))
    (is (not (proved? '(forall [m (Map Nat {:k Int :v Int})]
                         (let [xs (map :v (sort-by :k (vals m)))]
                           (or (empty? xs) (apply <= xs)))))))))

(deftest reduce-over-sorted-keys
  (testing "frame preservation of untouched record fields"
    (is (proved? '(forall [s {:a (Map Nat Int) :b Int}]
                    (= (:b (reduce (fn [acc k] (assoc-in acc [:a k] 0))
                                   s
                                   (sort (keys (:a s)))))
                       (:b s))))))
  (testing "lockstep equivalence of two folds over the same sorted keys"
    (is (proved? '(forall [s {:a (Map Nat Int) :b Int}]
                    (= (:a (reduce (fn [acc k] (assoc-in acc [:a k] (+ 1 (get (:a acc) k 0))))
                                   s
                                   (sort (keys (:a s)))))
                       (:a (reduce (fn [acc k] (assoc-in acc [:a k] (inc (get (:a acc) k 0))))
                                   s
                                   (sort (keys (:a s))))))))))
  (testing "soundness: mutated fields and non-equivalent folds must not be proved"
    (is (not (proved? '(forall [s {:a (Map Nat Int) :b Int}]
                         (= (:b (reduce (fn [acc k] (assoc acc :b (inc (:b acc))))
                                        s
                                        (sort (keys (:a s)))))
                            (:b s))))))
    (is (not (proved? '(forall [s {:a (Map Nat Int) :b Int}]
                         (= (:a (reduce (fn [acc k] (assoc-in acc [:a k] 1))
                                        s
                                        (sort (keys (:a s)))))
                            (:a (reduce (fn [acc k] (assoc-in acc [:a k] 2))
                                        s
                                        (sort (keys (:a s))))))))))))
