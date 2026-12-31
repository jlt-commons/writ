(ns writ.prove-false-laws-test
  "Laws the prover once proved, or could have, that are false: each with
  inputs it is false at, run here as plain Clojure, and none of them
  proved.  Beside them, true laws of the same shapes, which are."
  (:require [clojure.set]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [writ.prove :as prover]))

(defn- proved?
  "Is body proved?  Under :total, that it never throws too."
  [bs body & {:keys [total]}]
  (boolean (:proved (prover/prove-law
                      {:prop (reduce (fn [acc [x t]] (list 'forall [x t] acc)) body (reverse (partition 2 bs)))
                       :defs {} :tenv {} :target 'none :own {} :allow-vacuous true :total total}))))

(defn- holds-at?
  "Law body's value with its variables bound as at, a map, says."
  [body at]
  (let [vs (vec (keys at))
        body (walk/postwalk #(if (and (seq? %) (= '=> (first %))) (list 'if (second %) (nth % 2) true) %) body)]
    (boolean (apply (eval (list 'fn vs body)) (map at vs)))))

(defn- refused
  "Each of laws, [bindings body inputs], is false at its inputs and is not
  proved."
  [laws]
  (doseq [[bs body at] laws]
    (is (not (holds-at? body at)) (pr-str body))
    (is (not (proved? bs body)) (pr-str body))))

(defn- all-proved [laws]
  (doseq [[bs body] laws]
    (is (proved? bs body) (pr-str body))))

(deftest sets-of-unknown-elements
  (refused
    '[[[v (Vec Int) w (Vec Int)] (= (set v) (set w)) {v [1] w []}]
      [[v (Vec Int)] (= #{} (set v)) {v [1]}]
      [[n Nat m Nat] (= (range 0 n) (range 0 m)) {n 0 m 1}]
      [[n Nat m Nat] (= (set (range 0 n)) (set (range 0 m))) {n 0 m 1}]
      [[s (Set Int)] (= (conj s :a) (conj s :b)) {s #{}}]
      [[s (Set Int)] (= (into s [:a]) (into s [:b])) {s #{}}]
      [[s (Set Int) t (Set Int) u (Set Int)] (= (clojure.set/union s t) (clojure.set/union s u)) {s #{} t #{1} u #{}}]
      [[s (Set Int)] (= (contains? s 1) (contains? s [1])) {s #{1}}]])
  (all-proved
    '[[[s (Set Int)] (= (conj (conj s 1) 2) (conj (conj s 2) 1))]
      [[s (Set Int)] (= (conj (conj s :a) 2) (conj (conj s 2) :a))]
      [[s (Set Int) t (Set Int)] (= (clojure.set/union s t) (clojure.set/union t s))]
      [[n Nat] (= (range 0 n) (range n))]
      [[n Nat m Nat] (=> (= (set (range n)) (set (range m))) (= n m))]]))

(deftest a-set-s-equal-elements-count-once
  (refused
    '[[[a Int b Int] (= 2 (count (map inc (hash-set a b)))) {a 1 b 1}]
      [[a Int b Int] (= 2 (count (sort (map inc (hash-set a b))))) {a 1 b 1}]
      [[a Int b Int] (= 2 (count (mapcat (fn [x] [x]) (hash-set a b)))) {a 1 b 1}]
      ;; and a seq's do not
      [[b Bool] (= 2 (count (filter (fn [x] (if b true true)) [3 1 3]))) {b true}]]))

(deftest a-string-is-a-seq-of-chars
  (refused
    '[[[s String] (= 7 (count s)) {s "a"}]
      [[s String] (= 7 (first s)) {s "a"}]
      [[s String] (= 7 (empty? s)) {s "a"}]
      [[s String] (= 7 (seq s)) {s "a"}]
      [[s String] (= 7 (nth s 0)) {s "a"}]
      [[s String] (= 7 (last s)) {s "a"}]
      [[s String] (= 7 (count (rest s))) {s "a"}]
      [[s String] (= 7 (vec s)) {s "a"}]
      [[s String] (= 7 (map identity s)) {s "a"}]
      [[s String] (= 7 (count (set s))) {s "a"}]
      [[s String] (= 7 (count (into #{} s))) {s "a"}]
      [[s String] (= 7 (count (cons 1 s))) {s "a"}]
      [[s String] (= 7 (count (filter char? s))) {s "a"}]
      [[s String] (nil? (get s 0)) {s "a"}]
      [[x Any] (=> (string? x) (= 7 (count x))) {x "a"}]])
  (all-proved '[[[s String] (= (empty? s) (= 0 (count s)))]]))

(deftest sort-by-keys-that-are-no-integers
  (refused
    '[[[a Keyword b Keyword] (= 7 (count (sort [a b]))) {a :a b :b}]
      [[a String b String] (= 7 (count (sort [a b]))) {a "a" b "b"}]
      [[a Bool] (= 7 (count (sort [a]))) {a true}]
      [[r {:n String} q {:n String}] (= 7 (count (sort-by :n [r q]))) {r {:n "a"} q {:n "b"}}]
      [[v (Vec Keyword)] (or (empty? v) (= 5 (apply <= v))) {v [:a]}]
      [[v (Vec {:k Int :n Int})] (= (sort-by :k v) (sort-by :k (reverse v))) {v [{:k 1 :n 1} {:k 1 :n 2}]}]]))

(deftest items-of-a-filtered-vector
  (refused
    '[[[a Int b Int] (=> (pos? a) (= 99 (nth (filterv pos? [a b]) 0))) {a 1 b 0}]
      [[a Int b Int] (=> (pos? a) (= 99 (nth (filter pos? [a b]) 0))) {a 1 b 0}]
      [[a Int b Int] (=> (pos? a) (= 99 (subvec (filterv pos? [a b]) 0 1))) {a 1 b 0}]]))

(deftest an-item-put-in-a-vector-of-another-type
  (refused
    '[[[v (Vec Nat)] (=> (pos? (count v)) (<= 0 (nth (assoc v 0 -5) 0))) {v [1]}]
      [[v (Vec Nat)] (=> (pos? (count v)) (every? (fn [x] (<= 0 x)) (assoc v 0 -5))) {v [1]}]
      [[v (Vec Int)] (=> (pos? (count v)) (= 3 (nth (assoc v 0 :a) 0))) {v [1]}]
      [[v (Vec {:n Nat :d Bool}) i Nat]
       (=> (< i (count v)) (every? (fn [r] (<= 0 (:n r))) (update v i (fn [r] (assoc r :n -1)))))
       {v [{:n 1 :d true}] i 0}]
      [[r {:a Int} q {:a Int}] (not= r (assoc q :a 1)) {r {:a 1} q {:a 0}}]])
  (all-proved
    '[[[v (Vec Int) i Nat] (=> (< i (count v)) (= 7 (nth (assoc v i 7) i)))]
      [[v (Vec {:n Nat :d Bool}) i Nat]
       (=> (< i (count v)) (every? (fn [r] (<= 0 (:n r))) (update v i (fn [r] (assoc r :d true)))))]
      [[r {:a Int} q {:a Int}] (=> (= r (assoc q :a 1)) (= 1 (:a r)))]]))

(deftest merged-maps-with-keys-of-another-type
  (refused
    '[[[m (Map Int Int)] (= (merge m m) (assoc m "x" 1)) {m {}}]
      [[m (Map Int Int) k (Map Keyword Int)] (= (merge m k) (merge m m)) {m {} k {:a 1}}]
      [[m (Map Int Int)] (= (merge m {:x 1}) (merge m m)) {m {}}]
      ;; a key that is one of several values, or a throw
      [[v (Vec Int) m (Map Int Int)] (not (= (merge (assoc (assoc m 0 1) (nth v 2) 0) (assoc m 0 1)) m))
       {v [0 0 0] m {0 1}}]])
  (all-proved
    '[[[m (Map Int Int)] (= (merge m m) m)]
      [[m (Map Int Int) k Int] (= (merge m {k 1}) (assoc m k 1))]
      [[m (Map Int Int)] (= (merge m {:k 1}) (assoc m :k 1))]]))

(deftest folds-that-set-part-of-a-record
  (refused
    '[[[s {:m (Map Int {:a Int :b Int}) :x Int :y Int} j Int]
       (=> (contains? (:m s) j)
           (= (:b (get (:m (reduce (fn [acc k] (assoc-in acc [:m k] {:a 1 :b (:x acc)})) s (sort (keys (:m s))))) j))
              (:b (get (:m (reduce (fn [acc k] (assoc-in acc [:m k] {:a 2 :b (:y acc)})) s (sort (keys (:m s))))) j))))
       {s {:m {1 {:a 0 :b 0}} :x 1 :y 2} j 1}]]))

(deftest facts-of-one-path-stay-on-it
  (refused
    '[[[b Bool v (Vec Int)]
       (let [x (if b 1 nil)]
         (and (or b (not= 1 (count v)) (not= 1 (first v)))
              (if b (= (every? #{x} v) (every? (fn [e] (= e 1)) v)) true)))
       {b false v [1]}]]))

(deftest an-induction-s-hypothesis-is-a-law-that-returns
  (testing "the law throws at [] or 0, so it says nothing of the tail or the number before"
    (refused
      '[[[w (Vec Nat)] (not (apply > w)) {w [0]}]
        [[w (Vec Nat)] (< (nth w 0) (nth w 0)) {w [0]}]
        [[w (Vec Nat)] (not (= 0 (nth w 0))) {w [0]}]
        [[c Nat] (not (= c (nth [0 1] c))) {c 0}]
        [[v (Vec Int)] (not (apply < (next v))) {v [0 0]}]]))
  (testing "a law that returns there still has its hypothesis"
    (all-proved
      '[[[v (Vec Int)] (= v (vec (concat v [])))]
        [[v (Vec Int)] (= (count (map inc v)) (count v))]])))

(deftest keys-and-vals-of-an-empty-map-are-nil
  (refused
    '[[[m (Map Int Int)] (vals m) {m {}}]
      [[m (Map Int Int)] (some? (keys m)) {m {}}]
      [[m (Map Int Int)] (seq? (keys m)) {m {}}]])
  (all-proved
    '[[[m (Map Int Int)] (=> (seq m) (some? (keys m)))]
      [[m (Map Int Int)] (= (count (keys m)) (count (vals m)))]
      [[m (Map Int Nat)] (every? (fn [v] (<= 0 v)) (vals m))]
      [[m (Map Int Int)] (= (empty? (keys m)) (empty? m))]])
  (testing "an empty map's keys are nil where nil and an empty seq differ, also as an init"
    (refused
      '[[[m (Map Int Int)] (some? (let [ks (keys m)] ks)) {m {}}]
        [[m (Map Int Int)] (not (nil? (reduce (fn [a x] a) (keys m) []))) {m {}}]
        [[m (Map Int Int)] (every? (fn [v] (<= 0 v)) (vals m)) {m {0 -1}}]
        [[m (Map Int Int)] (some? (seq (keys m))) {m {}}]
        [[m (Map Int Int)] (= 1 (count (vals m))) {m {}}]])))

(deftest a-map-given-a-key-its-type-does-not-have
  (refused
    '[[[m (Map Nat Nat)] (every? (fn [e] (<= 0 (key e))) (assoc m -1 0)) {m {}}]
      [[m (Map Nat Nat)] (=> (empty? m) (not (some (fn [e] (<= (key e) -1)) (assoc m -1 0)))) {m {}}]
      [[m (Map Nat Nat)] (=> (empty? m) (nil? (seq (assoc m -1 0)))) {m {}}]
      [[m (Map Nat Nat)] (=> (empty? m) (empty? (vals (assoc m -1 0)))) {m {}}]])
  (all-proved
    '[[[m (Map Nat Nat)] (every? (fn [e] (<= 0 (key e))) (assoc m 1 0))]
      [[m (Map Nat Nat)] (every? (fn [e] (<= -1 (key e))) (assoc m -1 0))]]))

(deftest a-lazy-seq-throws-only-when-it-is-walked
  (refused
    '[[[a Int] (= 7 (map inc a)) {a 0}]
      [[a Int] (nil? (filter pos? a)) {a 0}]
      [[a Int] (= 7 (remove pos? a)) {a 0}]
      [[s (Set Int)] (= 7 (count (map count s))) {s #{}}]
      [[s (Set Int)] (= 7 (count (mapcat identity s))) {s #{}}]]))

(deftest sums-of-values-that-may-be-no-integers
  (refused
    '[[[v (Vec Int)] (= 7 (reduce + nil v)) {v []}]
      [[v (Vec Int)] (= 7 (reduce + :a v)) {v []}]
      [[v (Vec (Opt Int))] (integer? (apply + v)) {v [nil]}]
      [[m (Map Int (Opt Int))] (some? (apply + (vals m))) {m {0 nil}}]
      [[b Bool] (= 7 (merge b nil)) {b false}]]))

(deftest an-element-no-one-reads-may-throw
  (testing "a law that says nothing throws is not proved where a fn mapped over a vector or a map does"
    (doseq [[bs body at] '[[[v (Vec Int)] (some? (mapv name v)) {v [0]}]
                           [[v (Vec Int)] (<= 0 (count (map name v))) {v [0]}]
                           [[m (Map Keyword Int)] (some? (mapv inc m)) {m {:a 0}}]
                           [[ks (Vec Keyword)] (some? (filterv (complement pos?) ks)) {ks [:a]}]
                           [[ks (Vec Keyword)] (some? (apply + ks)) {ks [:a]}]
                           [[v (Vec (Opt Int))] (vector? (mapv inc v)) {v [nil]}]
                           [[a Int] (not (contains? #{} (count a))) {a 0}]]]
      (is (thrown? Throwable (holds-at? body at)) (pr-str body))
      (is (not (proved? bs body :total true)) (pr-str body))))
  (testing "and is where it does not"
    (is (proved? '[v (Vec Int)] '(vector? (mapv inc v)) :total true))
    (is (proved? '[v (Vec (Opt Int))] '(=> (every? some? v) (vector? (mapv inc v))) :total true))
    (is (proved? '[v (Vec (Opt Int))] '(vector? (mapv inc (filterv some? v))) :total true))))

(deftest a-counterexample-of-a-type-with-no-values-here-is-none
  (is (not (proved? '[ds (Vec Double)] '(not (subvec ds 1))))))

(deftest nth-of-nil-is-nil-at-any-index
  (refused
    '[[[v (Vec Int)] (= 7 (nth (seq v) -1)) {v []}]
      [[o (Opt (Vec Int))] (= 7 (nth o -1)) {o nil}]
      [[s (Set Int)] (= 7 (nth (seq s) -1)) {s #{}}]
      [[m (Map Int Int)] (= 7 (nth (keys m) -1)) {m {}}]])
  (all-proved
    '[[[v (Vec Int)] (= 7 (nth v -1 7))]
      [[o (Opt (Vec Int))] (=> (nil? o) (nil? (nth o -1)))]]))

(deftest nth-with-a-default-at-a-negative-index
  (refused
    '[[[v (Vec Int) i Int] (=> (< i 0) (= 1 (nth (cons 1 v) i 7))) {v [] i -1}]
      [[v (Vec Int) i Int] (=> (<= i 0) (= 1 (nth (into [1] v) i 7))) {v [] i -1}]])
  (all-proved
    '[[[v (Vec Int) i Int] (=> (= i 0) (= 1 (nth (cons 1 v) i 7)))]])
  (is (thrown? Throwable (nth (cons 1 [2]) -1)))
  (is (not (proved? '[v (Vec Int) i Int] '(=> (<= i 0) (= 1 (nth (cons 1 v) i))) :total true))))

(deftest a-fold-of-a-map-whose-step-is-nil-is-read
  (refused
    '[[[m (Map Int Int)] (some? (reduce (fn [q p] nil) 1 m)) {m {0 0}}]]))

(deftest arithmetic-on-one-argument-may-give-no-number
  (refused
    '[[[z Any] (if (max z) true false) {z false}]
      [[z Any] (not (nil? (min z))) {z nil}]
      [[z Bool] (boolean (max z)) {z false}]
      [[z Any] (if (+ z) true false) {z nil}]
      [[z Any] (not (nil? (* z))) {z nil}]])
  (all-proved
    '[[[n Int] (if (max n) true false)]
      [[n Int] (if (+ n) true false)]
      [[z Any] (if (- z) true false)]
      [[z Any n Int] (not (nil? (min z n)))]]))
