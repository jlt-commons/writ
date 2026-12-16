(ns writ.ground-check-test
  "The checks of the rewriter against the runtime agree with Clojure: a seq
  term is as lazy as the seq it stands for, and every rule and normal form
  returns where the term it rewrites does, across many seeds."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove.rewrite :as rw]
            [writ.prove.rewrite.rules :as rules]
            [writ.prove.term :as t]))

(defn- returns [x] (rules/returns #(t/evaluate x)))

(defn- norm [x] (rw/normalize (rw/context {}) x))

(def ^:private bad-filter
  ;; a seq that throws once realised: odd? of a NaN
  [:call 'filter [:fn '[p] [:call 'odd? 'p]] (t/value->term [##NaN])])

(deftest a-seq-term-is-lazy-as-clojure-is
  (testing "an unrealised seq that would throw is still a value"
    (is (= [:ok false] (returns [:call 'integer? [:sq [:econs t/tnil [:elems bad-filter]]]])))
    (is (= [:ok false] (returns [:call 'writ.prove.term/same
                                 [:sq [:econs t/tnil [:elems bad-filter]]] t/tnil]))))
  (testing "an element is computed when its place is reached"
    (is (= [:ok 1] (returns [:call 'first [:sq [:econs [:lit 1] [:econs [:bottom] t/enil]]]]))))
  (testing "realising it throws, as Clojure's does"
    (is (nil? (returns [:sq [:econs [:lit 1] [:elems bad-filter]]]))))
  (testing "a vector is built at once, as a vector literal is"
    (is (nil? (returns [:call 'integer? [:sq [:econs [:bottom] t/enil] :vector]])))
    (is (= [:ok [1 2]] (returns (t/value->term [1 2]))))))

(deftest the-seeds-that-disagreed-agree
  (testing "seed 11: (same (cons nil (filter inc ##NaN)) nil) is false, unrealised"
    (is (:ok (rw/ground-check 300 11))))
  (testing "seeds 14 and 41: a filter of ten NaNs runs the normaliser out of fuel, which
            claims nothing"
    (is (:ok (rw/ground-check 300 14)))
    (is (:ok (rw/ground-check 300 41)))))

(deftest apply-plus-folds-from-the-left
  (testing "(apply + [nil]) is (+ nil), which is nil, not (+ nil 0), which throws"
    (is (= [:ok nil] (returns (norm [:call 'apply [:cfn '+] (t/value->term [nil])])))))
  (testing "a sum of doubles keeps the order apply adds in"
    (let [x [:call 'apply [:cfn '+] (t/value->term [0.1 0.2 0.3])]]
      (is (= (second (returns x)) (second (returns (norm x)))))
      (is (= [:call '+ [:call '+ 'a 'b] 'c]
             (norm [:call 'apply [:cfn '+] [:sq [:econs 'a [:econs 'b [:econs 'c t/enil]]]]])))))
  (is (= [:lit 6] (norm [:call 'apply [:cfn '+] (t/value->term [1 2 3])]))))

(deftest drop-of-a-vectors-elements-needs-an-integer
  ;; (drop nil (seq [])) is (), (drop nil []) throws
  (is (= [:ok ()] (returns [:call 'drop t/tnil [:sq [:elems (t/value->term [])]]])))
  (is (not= [:call 'drop t/tnil 'v] (rw/normalize (rw/context {}) [:call 'drop t/tnil [:sq [:elems 'v]]])))
  (is (= [:call 'drop 'n 'v]
         (rw/normalize (rw/context {:types '{n Int}}) [:call 'drop 'n [:sq [:elems 'v]]]))))

(deftest every-rule-and-normal-form-agrees-on-many-seeds
  (doseq [s (range 1 201 7)]
    (is (:ok (rw/ground-check 200 s)) (str "ground-check, seed " s))
    (is (:ok (rw/self-test rules/pattern-rules 100 s)) (str "self-test, seed " s))))

(deftest subvec-is-a-vector
  ;; seed 5, once the ground check drew subvec: the rule gave take and drop's
  ;; elements, a seq, so (vector? (subvec [] 0 0)) ran to false
  (is (= [:lit true] (norm [:call 'vector? [:call 'subvec (t/value->term []) [:lit 0] [:lit 0]]])))
  (is (= :vector (t/sq-kind (rw/normalize (rw/context {:types '{v (Vec Int) i Int j Int}})
                                          [:call 'subvec 'v 'i 'j]))))
  (is (= [:ok "[2]"] (returns (norm [:call 'str [:call 'subvec (t/value->term [1 2]) [:lit 1]]]))))
  (is (:ok (rw/ground-check 300 5))))
