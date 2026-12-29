(ns writ.lean.clj-model-finite-test
  "A law over finite values taken to the kernel: a choice of literals as Bool parameters
  that spell each literal and nothing else, and a law over Bool parameters alone decided
  by the kernel's reduction at each of their values."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core-support :as core-support]
            [writ.spec-demo.kernel-laws]))

(use-fixtures :once core-support/isolated-session)

(def ^:private K 'writ.spec-demo.kernel-laws)

(def ^:private budget {})

(defn- check [law prop]
  (kl/ensure-session!)
  (kl/check-law K law prop {} budget))

(defn- values-of
  "Every value law-fn's one case spells for type t, by running its fn at each Bool choice."
  [t]
  (let [[c] (kl/law-fn (list 'forall ['x t] '(= x x)) {})
        n (count (:codecs c))
        form (:fn c)
        ;; (fn [c…] (let [x <value>] …)): the value form, run at each choice
        value (second (second (nth form 2)))]
    (set (for [bs (reduce (fn [acc _] (for [xs acc b [false true]] (conj xs b))) [[]] (range n))]
           (eval (list 'let (vec (interleave (second form) bs)) value))))))

(deftest a-choice-of-literals-is-each-of-them-and-nothing-else
  (is (= 1 (count (kl/law-fn '(forall [x (Or :white :black)] (= x x)) {}))))
  (is (= #{:white :black} (values-of '(Or :white :black))))
  (is (= #{0 1 2} (values-of '(Or 0 1 2))))
  (is (= #{:only} (values-of :only)))
  (testing "a choice of other types: the cases of each"
    (is (= 2 (count (kl/law-fn '(forall [x (Or :none Int)] (= x x)) {})))))
  (testing "a record of them is one case"
    (is (= 1 (count (kl/law-fn '(forall [s {:c (Tuple (Or :a :b) (Or :a :b)) :n (Or 0 1 2) :on Bool}] (= s s)) {}))))))

;; the script is not run: only the kernel's reduction at each value can check these
(defn- check-reduced [law prop]
  (with-redefs [b/prove-conforms! (fn [& _] (throw (ex-info "no script here" {})))]
    (:kernel (check law prop))))

(def ^:private T
  '{:active (Tuple Bool Bool Bool) :color (Tuple (Or :white :black) (Or :white :black)) :tpos (Or 0 1 2)})

(deftest a-law-over-finite-values-is-checked-by-reduction
  (is (= :checked (check-reduced 'deactivate
                                 (list 'forall ['s T]
                                       '(=> (get-in s [:active (get s :tpos)])
                                            (= false (get-in (assoc-in s [:active (get s :tpos)] false)
                                                             [:active (get s :tpos)])))))))
  (is (= :checked (check-reduced 'colour (list 'forall ['s T] '(contains? #{:white :black} ((get s :color) 1))))))
  (is (not= :checked (check-reduced 'over-strings '(forall [s String] (=> (empty? s) (= 0 (count s))))))
      "a non-reflexive law over strings is left to the script, which these tests do not run")
  (is (= :checked (:kernel (check 'over-strings-script '(forall [s String] (=> (empty? s) (= 0 (count s)))))))
      "and the same string law checks under the normal script")
  ;; one over integers the split closes, omega refuting the branch where n = n is false
  (is (= :checked (check-reduced 'over-ints '(forall [n Int] (= n n)))))
  (testing "and a law false at one of the values is not"
    (is (not= :checked (check-reduced 'colour-white (list 'forall ['s T] '(= :white ((get s :color) 0))))))
    (is (not= :checked (check-reduced 'not-all-passive (list 'forall ['s T] '(some true? (get s :active))))))))

(deftest a-set-of-literals-is-each-subset-of-them
  (is (= 1 (count (kl/law-fn '(forall [s (Set (Or :a :b :c))] (= s s)) {}))))
  (is (= #{#{} #{:a} #{:b} #{:c} #{:a :b} #{:a :c} #{:b :c} #{:a :b :c}}
         (values-of '(Set (Or :a :b :c)))))
  (is (= #{#{} #{true} #{false} #{true false}} (values-of '(Set Bool))))
  (testing "set ops over them are checked by reduction"
    (is (= :checked (check-reduced 'disj-drops (list 'forall '[s (Set (Or :a :b :c))]
                                                    '(not (contains? (disj s :a) :a))))))
    (is (= :checked (check-reduced 'conj-adds (list 'forall '[s (Set (Or :a :b :c))]
                                                   '(and (set? (conj s :b)) (contains? (conj s :b) :b)
                                                         (<= (count s) 3) (every? #{:a :b :c} s))))))
    (is (not= :checked (check-reduced 'disj-keeps (list 'forall '[s (Set (Or :a :b :c))]
                                                       '(contains? (disj s :a) :b)))))
    (is (not= :checked (check-reduced 'never-full (list 'forall '[s (Set (Or :a :b :c))]
                                                       '(< (count s) 3)))))))
