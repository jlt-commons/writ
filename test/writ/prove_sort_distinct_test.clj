(ns writ.prove-sort-distinct-test
  "Symbolic prover tests for sort, sort-by, distinct, set/ordered-seq order,
  aggregates over filters closing over maps, (apply <= / < ...), and reduce
  over sorted sequences (writ#220). Each feature has both positive laws that
  must be proved and negative/false laws that must NOT be proved."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove :as prover]
            [writ.prove.symbolic :as sym]))

(defn- nested
  "(forall [a A b B] body) as the prover takes it, one binder a forall."
  [[_ bs body]]
  (reduce (fn [acc [x t]] (list 'forall [x t] acc)) body (reverse (partition 2 bs))))

(defn- proved?
  ([prop] (proved? prop nil))
  ([prop opts]
   (boolean (:proved (prover/prove-law
                      (merge {:prop (nested prop) :defs {} :tenv {} :target 'none :own {}
                              :allow-vacuous true}
                             opts))))))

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

(deftest soundness-regressions
  (testing "1. seq-append clears :distinct (conj onto distinct sorted keys can duplicate)"
    (is (not (proved? '(forall [m (Map Nat Int)]
                         (= (count (conj (vec (sort (keys m))) 1))
                            (count (distinct (conj (vec (sort (keys m))) 1)))))))))

  (testing "2. sorting (conj v -1) over (Vec Nat) widens element type and stays consistent"
    (is (not (proved? '(forall [v (Vec Nat)]
                         (every? (fn [x] (<= 0 x)) (sort (conj v -1)))))))
    (is (not (proved? '(forall [v (Vec Nat)]
                         (not (some #{-1} (sort (conj v -1))))))))
    (is (not (proved? '(forall [v (Vec Nat)]
                         (= 0 (count (sort (conj v -1)))))))))

  (testing "3. record fold rejects reducers that dissoc fields or change field types"
    (is (not (proved? '(forall [s {:a (Map Nat Int) :b Int}]
                         (contains? (reduce (fn [acc k] (dissoc acc :b))
                                            s
                                            (sort (keys (:a s))))
                                    :b)))))
    (is (not (proved? '(forall [s {:a (Map Nat Int) :b Int}]
                         (integer? (:b (reduce (fn [acc k] (assoc acc :b :not-an-int))
                                               s
                                               (sort (keys (:a s))))))))))
    (is (not (proved? '(forall [s {:a (Map Nat Nat) :b Int}]
                         (every? (fn [x] (<= 0 x))
                                 (vals (:a (reduce (fn [acc k] (assoc-in acc [:a k] -1))
                                                   s
                                                   (sort (keys (:a s))))))))))))

  (testing "4. record fold induction accounts for appended suffix elements and slice offsets"
    (is (not (proved? '(forall [s {:a (Map Nat Int) :b Int} v (Vec Nat)]
                         (= (:a (reduce (fn [acc x] (assoc-in acc [:a 0] (if (< x 0) 1 0)))
                                        s
                                        (conj v -1)))
                            (:a (reduce (fn [acc x] (assoc-in acc [:a 0] 0))
                                        s
                                        (conj v -1))))))))
    (is (not (proved? '(forall [s {:a (Map Nat Int) :b Int} v (Vec Nat)]
                         (= (:b (reduce (fn [acc x] (if (< x 0) (assoc acc :b 99) acc))
                                        s
                                        (conj v -1)))
                            (:b s)))))))

  (testing "5. map aggregates distinguish :keys and :vals projections"
    (is (not (proved? '(forall [m (Map Nat Nat) n (Map Nat Int)]
                         (= (count (filter (fn [x] (contains? n x)) (keys m)))
                            (count (filter (fn [x] (contains? n x)) (vals m)))))))))

  (testing "6. converting an ordered filtered seq to a Clojure set strips :ordered"
    (is (not (proved? '(forall [x Int y Int z Int]
                         (=> (and (not= x y) (not= x z) (not= y z))
                             (= y (first (set (remove #{x} [x y z])))))))))
    (is (not (proved? '(forall [x Int y Int z Int]
                         (=> (and (not= x y) (not= x z) (not= y z))
                             (= [y z] (vec (set (remove #{x} [x y z]))))))))))

  (testing "7. sorting updated maps widens element and key types across :stores"
    (is (not (proved? '(forall [m (Map Nat Nat)]
                         (every? (fn [x] (<= 0 x)) (sort (vals (assoc m 0 -1))))))))
    (is (not (proved? '(forall [m (Map Nat Nat)]
                         (every? (fn [x] (<= 0 x)) (sort (keys (assoc m -1 0))))))))
    (is (not (proved? '(forall [m (Map Nat Nat)]
                         (=> (empty? m) (empty? (sort (vals (assoc m -1 0)))))))))
    (is (proved? '(forall [m (Map Nat Int)]
                    (every? (fn [k] (<= 0 k)) (sort (keys (assoc m 0 1))))))))

  (testing "8. index conformity requires guarded equalities to be entailed by active guards"
    (is (not (proved? '(forall [s {:idx (Index :id {:id Int :v Int}) :xs (Vec Int) :ys (Vec Int)} v (Vec Int)]
                         (=> (or (= (:xs s) (:ys s)) true)
                             (let [res (reduce (fn [acc _]
                                                 (assoc-in acc [:idx (count (:xs s))]
                                                           {:id (count (:ys s)) :v 1}))
                                               s (conj v 0))]
                               (every? (fn [k] (= (:id (get (:idx res) k)) k)) (keys (:idx res)))))))))
    (is (proved? '(forall [s {:idx (Index :id {:id Int :v Int}) :b Int}]
                    (= (:b (reduce (fn [acc k]
                                     (if-let [o (get (:idx acc) k)]
                                       (assoc-in acc [:idx k] (assoc o :v 1))
                                       acc))
                                   s (sort (keys (:idx s)))))
                       (:b s))))))

  (testing "9. unordered distinct seqs do not compare unequal to vectors by shape alone"
    (is (not (proved? '(forall [x Int] (not= (seq #{x}) [x])))))
    (is (not (proved? '(forall [x Int] (not= (distinct #{x}) [x])))))
    (is (proved? '(forall [x Int] (not= #{x} [x])))))

  (testing "10. run-once memo does not cross :total false (hypothesis) to :total true (goal)"
    (let [[defs] (prover/definitions
                  [['tot.ns '[(ns tot.ns)
                              (defn boom [x] (let [_ (quot 1 x)] 42))
                              (defn bad-fold [s]
                                (reduce (fn [acc k]
                                          (let [_ (quot 1 k)]
                                            (assoc-in acc [:a k] 0)))
                                        s (sort (keys (:a s)))))]]])]
      (is (not (proved? '(forall [x Int] (=> (integer? (boom x)) (= (boom x) 42)))
                        {:defs defs :total true :target 'tot.ns :own {'boom 'tot.ns/boom}})))
      (is (not (proved? '(forall [s {:a (Map Int Int) :b Int}]
                           (=> (integer? (:b (bad-fold s)))
                               (= (:b (bad-fold s)) (:b s))))
                        {:defs defs :total true :target 'tot.ns :own {'bad-fold 'tot.ns/bad-fold}})))))

  (testing "11. distinctness witnesses widen :amap key types across active :stores"
    (is (not (proved? '(forall [m (Map Nat Int)]
                         (let [xs (vals (assoc (assoc m -1 7) -2 7))]
                           (=> (empty? m) (= (count (distinct xs)) (count xs)))))))))

  (testing "12. seq? recognizes unordered non-set sequences while keeping sets false"
    (let [opts {:types '{x Int} :defs {} :tenv {}}
          sym-proved? (fn [g] (boolean (try (sym/prove opts [] g) (catch Throwable _ false))))]
      (is (not (sym-proved? [:call 'not [:call 'seq? [:call 'seq [:call 'hash-set 'x]]]])))
      (is (sym-proved? [:call 'seq? [:call 'seq [:call 'hash-set 'x]]]))
      (is (sym-proved? [:call 'not [:call 'seq? [:call 'hash-set 'x]]]))
      (is (not (sym-proved? [:call 'seq? [:call 'hash-set 'x]])))
      ;; End-to-end through prover/prove-law via map destructuring (which emits seq?):
      (is (not (proved? '(forall [x Int] (let [{:keys [a]} (seq #{x})] (nil? a))))))))

  (testing "13. closure signatures retain observable :kind so vector?-dependent aggregates never collide"
    (is (not (proved? '(forall [m (Map Nat Int) xs (Vec Int)]
                         (let [s1 (sort xs)
                               s2 (vec (sort xs))]
                           (= (count (filter (fn [_] (vector? s1)) (vals m)))
                              (count (filter (fn [_] (vector? s2)) (vals m)))))))))
    (is (not (proved? '(forall [m (Map Nat Int) x Int y Int]
                         (let [s1 (remove #{x} [x y])
                               s2 (vec (remove #{x} [x y]))]
                           (= (count (filter (fn [_] (vector? s1)) (vals m)))
                              (count (filter (fn [_] (vector? s2)) (vals m))))))))))

  (testing "14. conditional :set merges preserve collection identity (:clj-set, :ordered, :kind)"
    (let [opts {:types '{b Bool} :defs {} :tenv {}}
          sym-proved? (fn [g] (boolean (try (sym/prove opts [] g) (catch Throwable _ false))))]
      (is (not (sym-proved? [:call 'seq? [:if 'b [:call 'hash-set [:lit 1]] [:call 'range [:lit 2]]]]))))
    (is (not (proved? '(forall [b Bool] (sequential? (if b #{1} (range 2)))))))
    (is (not (proved? '(forall [b Bool] (set? (if b #{1} (range 2)))))))
    (is (proved? '(forall [b Bool] (= (sequential? (if b #{1} (range 2))) (not b)))))
    (is (proved? '(forall [b Bool] (= (set? (if b #{1} (range 2))) b))))
    (is (not (proved? '(forall [b Bool x Int y Int]
                         (not (vector? (if b (vec (remove #{x} [x y])) (remove #{x} [x y]))))))))
    (is (proved? '(forall [b Bool x Int y Int]
                    (= (vector? (if b (vec (remove #{x} [x y])) (remove #{x} [x y]))) b)))))

  (testing "15. interval sig-set retains observable collection flags across range vs (set (range ...))"
    (let [[defs] (prover/definitions
                  [['sig.ns '[(ns sig.ns)
                              (defn cnt-set [m s]
                                (count (filter (fn [x] (and (pos? x) (set? s))) (vals m))))
                              (defn cnt-seq [m s]
                                (count (filter (fn [x] (and (pos? x) (sequential? s))) (vals m))))]]])
          opts {:defs defs :target 'sig.ns :own {'cnt-set 'sig.ns/cnt-set
                                                 'cnt-seq 'sig.ns/cnt-seq}}]
      (is (not (proved? '(forall [m (Map Nat Int) n Nat]
                           (= (cnt-set m (range n))
                              (cnt-set m (set (range n)))))
                        opts)))
      (is (not (proved? '(forall [m (Map Nat Int) n Nat]
                           (= (cnt-seq m (range n))
                              (cnt-seq m (set (range n)))))
                        opts)))))

  (testing "16. callable set fn-sig preserves element structure instead of flattening"
    (is (not (proved? '(forall [m (Map Nat Int)]
                         (= (count (filter #{1} (vals m)))
                            (count (filter #{[1]} (vals m))))))))
    (is (not (proved? '(forall [m (Map Nat (Vec Int))]
                         (= (count (filter #{1} (vals m)))
                            (count (filter #{[1]} (vals m)))))))))

  (testing "17. guarded vector contains? checks index bounds, not element membership"
    (is (not (proved? '(forall [x Int] (not (contains? (vec (filter pos? [x])) 0))))))
    (is (proved? '(forall [x Int] (= (contains? (vec (filter pos? [x])) 0) (pos? x)))))
    (is (proved? '(forall [x Int] (not (contains? (vec (filter pos? [x])) :k)))))
    (is (not (proved? '(forall [x Int] (=> (pos? x) (contains? (filter pos? [x]) x)))))))

  (testing "18. conj and disj on interval-backed sets drop stale :interval metadata"
    (is (not (proved? '(forall [n Nat] (= n (count (sort (conj (set (range n)) n))))))))
    (is (not (proved? '(forall [n Nat] (=> (pos? n) (= n (count (sort (disj (set (range n)) 0)))))))))
    (is (not (proved? '(forall [n Nat] (= n (count (conj (set (range n)) n)))))))
    (is (not (proved? '(forall [n Nat] (=> (pos? n) (= n (count (disj (set (range n)) 0))))))))
    (is (proved? '(forall [n Nat] (contains? (conj (set (range n)) n) n))))
    (is (proved? '(forall [n Nat] (not (contains? (disj (set (range n)) 0) 0))))))

  (testing "19. conj and disj on predicate-backed sets drop stale :pred metadata"
    (let [[defs] (prover/definitions
                  [['pred.ns '[(ns pred.ns)
                               (defn cnt [m s]
                                 (count (filter (fn [x] (contains? s x)) (vals m))))]]])
          opts {:defs defs :target 'pred.ns :own {'cnt 'pred.ns/cnt}}]
      (is (not (proved? '(forall [m (Map Nat Int) s (Set Int)]
                           (= (cnt m s) (cnt m (conj s 1))))
                        opts)))
      (is (not (proved? '(forall [m (Map Nat Int) s (Set Int)]
                           (= (cnt m s) (cnt m (disj s 1))))
                        opts)))
      (is (proved? '(forall [m (Map Nat Int) s (Set Int)]
                      (= (cnt m s) (cnt m s)))
                   opts)))))
