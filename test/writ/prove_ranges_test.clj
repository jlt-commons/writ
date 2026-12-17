(ns writ.prove-ranges-test
  "writ's prover over a range of symbolic size and a vector of unknown length changed at an
  index (writ-c7d.36): (every? f (range lo hi)) and (some f (range lo hi)) are quantifiers
  over the integers in [lo, hi), instantiated at the indices the formula reads, and (assoc
  v i x) of a vector of unknown length is a new vector, equal to v but at i.  Each rule with
  a law that holds, proved, and one that does not, left unproved."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove :as prover]
            [writ.prove.scheme :as sc]
            [writ.prove.symbolic :as sym]))

(defn- nested
  "(forall [a A b B] body) as the prover takes it, one binder a forall."
  [[_ bs body]]
  (reduce (fn [acc [x t]] (list 'forall [x t] acc)) body (reverse (partition 2 bs))))

(defn- proved? [prop]
  (boolean (:proved (prover/prove-law {:prop (nested prop) :defs {} :tenv {} :target 'none :own {}
                                       :allow-vacuous true}))))

(deftest every-over-a-range
  (is (proved? '(forall [n Nat] (every? (fn [i] (< i n)) (range n)))))
  (is (proved? '(forall [a Int b Int] (every? (fn [i] (<= a i)) (range a b)))))
  (is (not (proved? '(forall [n Nat] (every? (fn [i] (< i (dec n))) (range n))))))
  (testing "a fact over a range is used where the formula reads an index in it"
    (is (proved? '(forall [v (Vec Int) j Nat]
                    (=> (and (< j (count v)) (every? (fn [i] (pos? (v i))) (range (count v))))
                        (pos? (v j))))))
    (is (not (proved? '(forall [v (Vec Int) j Nat]
                         (=> (and (<= j (count v)) (every? (fn [i] (pos? (v i))) (range (count v))))
                             (pos? (get v j 0)))))))))

(deftest some-over-a-range
  (is (proved? '(forall [n Nat t Nat] (=> (< t n) (boolean (some (fn [i] (= i t)) (range n)))))))
  (is (proved? '(forall [n Nat] (=> (pos? n) (boolean (some (fn [i] (= i 0)) (range n)))))))
  (is (not (proved? '(forall [n Nat] (boolean (some (fn [i] (= i 0)) (range n)))))))
  (is (proved? '(forall [v (Vec Bool)]
                  (=> (not-any? true? v) (not (some (fn [i] (v i)) (range (count v)))))))))

(deftest assoc-of-a-vector-of-unknown-length
  (is (proved? '(forall [v (Vec Int) j Nat] (=> (< j (count v)) (= 7 (get (assoc v j 7) j))))))
  (is (proved? '(forall [v (Vec Int) j Nat] (=> (< j (count v)) (= (count v) (count (assoc v j 7)))))))
  (is (proved? '(forall [v (Vec Int) i Nat j Nat]
                  (=> (and (< i (count v)) (< j (count v)) (not= i j)) (= (v j) (get (assoc v i 7) j))))))
  (is (not (proved? '(forall [v (Vec Int) i Nat j Nat]
                       (=> (and (< i (count v)) (< j (count v))) (= (v j) (get (assoc v i 7) j)))))))
  (testing "a quantified fact carries over the assoc"
    (is (proved? '(forall [v (Vec Int) i Nat]
                    (=> (and (< i (count v)) (every? pos? v)) (every? pos? (assoc v i 5))))))
    (is (proved? '(forall [v (Vec Int) i Nat]
                    (=> (and (< i (count v)) (every? (fn [j] (pos? (v j))) (range (count v))))
                        (every? (fn [j] (pos? (get (assoc v i 5) j))) (range (count v)))))))
    (is (not (proved? '(forall [v (Vec Int) i Nat]
                         (=> (and (< i (count v)) (every? pos? v)) (every? pos? (assoc v i 0)))))))))

(deftest a-goal-over-a-range-is-a-forall
  ;; (every? (fn [i] b) (range n)) as the law's goal is b for an Int i in [0, n): no
  ;; quantifier for the solver to instantiate
  (is (= '(forall [n Nat] (forall [i_0 Int] (=> (clojure.core/let [] (clojure.core/and (clojure.core/<= 0 i_0) (clojure.core/< i_0 n)))
                                                (clojure.core/let [i i_0] (< i n)))))
         (sc/intro-ranges '(forall [n Nat] (every? (fn [i] (< i n)) (range n))))))
  (is (= '(forall [n Nat] (every? (fn [i] (< i n)) (range 0.5 n))) (sc/intro-ranges '(forall [n Nat] (every? (fn [i] (< i n)) (range 0.5 n)))))
      "a range from a bound that is no integer literal is left alone")
  (is (proved? '(forall [n Nat] (every? (fn [i] (every? (fn [j] (< (+ i j) (* 2 n))) (range n))) (range n)))))
  (is (not (proved? '(forall [n Nat] (every? (fn [i] (every? (fn [j] (< (+ i j) (- (* 2 n) 2))) (range n))) (range n))))))
  (is (proved? '(forall [s {:n Nat}] (=> (pos? (:n s)) (every? (fn [i] (< i (:n s))) ((fn [x _] (range (:n x))) s {}))))))
  (is (not (proved? '(forall [s {:n Nat} m Nat] (every? (fn [i] (< i m)) ((fn [x _] (range (:n x))) s {}))))))

)
(deftest equal-vectors-of-unknown-length
  ;; equal exactly when as long and equal at each index: so one that differs at an index
  ;; the law reads is not equal
  (is (proved? '(forall [v (Vec Int)] (=> (pos? (count v)) (= v (assoc v 0 (get v 0)))))))
  (is (proved? '(forall [v (Vec Int)] (=> (and (pos? (count v)) (= 1 (get v 0))) (not= v (assoc v 0 2))))))
  (is (proved? '(forall [v (Vec (Or :a :b))] (=> (and (< 1 (count v)) (= :b (get v 1))) (not= v (assoc v 1 :a))))))
  (is (not (proved? '(forall [v (Vec Int)] (=> (pos? (count v)) (= v (assoc v 0 7)))))))
  (is (not (proved? '(forall [v (Vec Int)] (=> (pos? (count v)) (not= v (assoc v 0 7))))))))

(deftest a-range-under-a-let-is-a-forall
  (is (= '(forall [n Nat] (forall [i_0 Int] (=> (clojure.core/let [m n] (clojure.core/let [] (clojure.core/and (clojure.core/<= 0 i_0) (clojure.core/< i_0 m))))
                                                 (clojure.core/let [m n] (clojure.core/let [i i_0] (< i m))))))
         (sc/intro-ranges '(forall [n Nat] (clojure.core/let [m n] (every? (fn [i] (< i m)) (range m)))))))
  (is (proved? '(forall [n Nat] (let [m (inc n)] (every? (fn [i] (<= i n)) (range m))))))
  (is (not (proved? '(forall [n Nat] (let [m (inc n)] (every? (fn [i] (< i n)) (range m))))))))

(deftest a-certificate-in-parts-names-a-split-of-its-goal
  ;; a goal proved in parts is checked by taking it apart the same way: a split the goal
  ;; has not, or one under :total, where a throw is asked about, proves nothing
  (let [g [:if [:call 'pos? 'n] [:call 'pos? 'n] [:lit true]]]
    (is (false? (sym/verify {} [] [:call 'pos? 'n] {:split [:disjunct 0] :parts [{}]})))
    (is (false? (sym/verify {} [] g {:split [:disjunct 7] :parts [{}]})))
    (is (false? (sym/verify {} [] g {:split [:disjunct 0] :parts []})))
    (is (false? (sym/verify {:total true} [] g {:split [:disjunct 1] :parts [{}]})))))

