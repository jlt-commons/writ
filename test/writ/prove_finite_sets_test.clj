(ns writ.prove-finite-sets-test
  "What the prover reads of sets and maps over finitely many literals: a set of a choice
  of literals is each subset of them, conj/disj/set?/every?/some over it, a map of literal
  keys, zipmap, every? over a map's entries, and the order a set or map does not promise."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove :as prover]))

(defn- proved? [prop]
  (boolean (:proved (prover/prove-law {:prop prop :defs {} :tenv {} :target 'none :own {}
                                       :allow-vacuous true}))))

(deftest a-set-of-literals-is-a-subset-of-them
  (is (proved? '(forall [s (Set (Or :a :b :c))] (set? s))))
  (is (not (proved? '(forall [s (Set (Or :a :b :c))] (vector? s)))))
  (is (proved? '(forall [s (Set (Or :a :b :c))] (<= (count s) 3))))
  (is (not (proved? '(forall [s (Set (Or :a :b :c))] (<= (count s) 2)))))
  (is (proved? '(forall [s (Set (Or :a :b :c))] (every? #{:a :b :c} s))))
  (is (not (proved? '(forall [s (Set (Or :a :b :c))] (every? #{:a :b} s))))))

(deftest conj-and-disj-on-a-set
  (is (proved? '(forall [s (Set (Or :a :b :c))] (not (contains? (disj s :a) :a)))))
  (is (not (proved? '(forall [s (Set (Or :a :b :c))] (contains? (disj s :a) :a)))))
  (is (proved? '(forall [s (Set (Or :a :b :c))] (contains? (conj s :b) :b))))
  (is (not (proved? '(forall [s (Set (Or :a :b :c))] (= s (conj s :b))))))
  (is (proved? '(forall [s (Set (Or :a :b :c))] (= (conj (disj s :a) :a) (conj s :a)))))
  (is (not (proved? '(forall [s (Set (Or :a :b :c))] (= (disj (conj s :a) :a) s))))))

(deftest some-over-a-set-is-any-truthy-answer
  (is (proved? '(forall [s (Set (Or :a :b))] (= (some #{:a} s) (if (contains? s :a) :a nil)))))
  (is (not (proved? '(forall [s (Set (Or :a :b))] (= (some #{:a} s) :a)))))
  (is (proved? '(forall [s (Set (Or :a :b))] (= (boolean (some (fn [x] (= x :b)) s)) (contains? s :b)))))
  (testing "nil, not false, when no answer is truthy"
    (is (not (proved? '(forall [s (Set (Or :a :b))] (= (some (fn [x] (= x :b)) s) (contains? s :b)))))))
  (testing "of differing answers, one of them, which one not known"
    (is (proved? '(forall [s (Set (Or 1 2))] (let [y (some (fn [x] x) s)] (or (nil? y) (contains? s y))))))
    (is (not (proved? '(forall [s (Set (Or 1 2))] (=> (= s #{1 2}) (= 1 (some (fn [x] x) s)))))))))

(deftest some-over-one-set-picks-alike-each-time
  ;; one set object iterates in one order, so each copy of a term over it
  ;; (a let the translation inlines) picks the same element (writ-c7d.49)
  (is (proved? '(forall [s (Set (Or 1 2))] (let [y (some (fn [x] x) s)] (or (nil? y) (= y 1) (= y 2))))))
  (is (proved? '(forall [s (Set (Or 1 2))] (= (some (fn [x] x) s) (some (fn [x] x) s)))))
  (is (proved? '(forall [s (Set (Or 1 2))] (let [y (some (fn [x] x) s)] (or (nil? y) (contains? #{1 2} y))))))
  (testing "still which one is not known"
    (is (not (proved? '(forall [s (Set (Or 1 2))] (let [y (some (fn [x] x) s)] (or (nil? y) (= y 1)))))))
    (is (not (proved? '(forall [s (Set (Or 1 2))] (=> (= s #{1 2}) (= 1 (some (fn [x] x) s))))))))
  (testing "a set built anew is another object, which may iterate otherwise"
    (is (not (proved? '(forall [s (Set (Or 1 2))] (= (some (fn [x] x) (set s)) (some (fn [x] x) s))))))
    (is (not (proved? '(forall [s (Set (Or 1 2))] (forall [t (Set (Or 1 2))] (=> (= s t) (= (some (fn [x] x) s) (some (fn [x] x) t)))))))))
  (testing "a different test picks by its own answers"
    (is (not (proved? '(forall [s (Set (Or 1 2 3))] (=> (contains? s 3) (= (some (fn [x] x) s) (some (fn [x] (when (not= x 3) x)) s)))))))))

(deftest a-map-of-literal-keys
  (is (proved? '(forall [m (Map (Or :a :b) Int)] (<= (count m) 2))))
  (is (not (proved? '(forall [m (Map (Or :a :b) Int)] (<= (count m) 1)))))
  (is (proved? '(forall [m (Map (Or :a :b) Int)] (every? (fn [[k v]] (contains? #{:a :b} k)) m))))
  (is (not (proved? '(forall [m (Map (Or :a :b) Int)] (every? (fn [[k v]] (= :a k)) m)))))
  (testing "empty? and keys: (keys {}) is nil"
    (is (proved? '(forall [m (Map (Or :a :b) Int)] (= (empty? m) (= 0 (count m))))))
    (is (not (proved? '(forall [m (Map (Or :a :b) Int)] (not (empty? m))))))
    (is (proved? '(forall [m (Map (Or :a :b) Int)] (=> (empty? m) (nil? (keys m))))))
    (is (proved? '(forall [m (Map (Or :a :b) Int)] (=> (not (empty? m)) (sequential? (keys m))))))
    (is (not (proved? '(forall [m (Map (Or :a :b) Int)] (sequential? (keys m))))))))

(deftest zipmap-of-keys-and-values
  (is (proved? '(forall [x Int] (= {:a x :b x} (zipmap #{:a :b} (repeat x))))))
  (is (not (proved? '(forall [x Int] (= {:a x :b 0} (zipmap #{:a :b} (repeat x)))))))
  (is (proved? '(forall [x Int] (forall [y Int] (= {:a x :b y} (zipmap [:a :b] [x y]))))))
  (is (not (proved? '(forall [x Int] (forall [y Int] (= {:a y :b x} (zipmap [:a :b] [x y]))))))))

(deftest the-order-of-a-seq-is-not-a-sets
  (testing "sequential? of a range, a filter, keys"
    (is (proved? '(forall [n Int] (sequential? (range n)))))
    (is (proved? '(forall [xs (List Int)] (sequential? (filter odd? xs))))))
  (testing "a set is not = to a vector of its elements"
    (is (proved? '(forall [x Int] (not= #{x} [x]))))
    (is (not (proved? '(forall [x Int] (= #{x} [x]))))))
  (testing "vals of two maps in different orders are not = as seqs, but are as sets"
    (is (not (proved? '(forall [x Int] (forall [y Int] (= (vals {:a x :b y}) (vals {:b y :a x})))))))
    (is (proved? '(forall [x Int] (forall [y Int] (= (set (vals {:a x :b y})) (set (vals {:b y :a x})))))))))

(deftest into-a-list-keeps-duplicates
  (is (not (proved? '(forall [x Int] (= 1 (count (into (list) [x x]))))))))
