(ns writ.lean.surface.if-comparison-carrier-test
  "An `if` over a comparison takes the comparison's carrier from its
  operands, as the Bool comparison does: an Int comparison lifts to `dite`
  with Int's decision procedures, and a literal branch next to an Int branch
  is an Int.  The kernel evaluates in place of Ansatz's compiled functions;
  the well-founded-recursion case is left out with well-founded recursion.

  Ported from Ansatz's test/ansatz/surface/if_comparison_carrier_test.clj
  (Apache 2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs :refer [runs-to?]]
            [writ.lean.expr :as e]))

(use-fixtures :once cs/isolated-session)

(defn- value-str [n] (e/->string (:value (cs/decl (str n)))))

(defn- runs [f & cases]
  (every? (fn [[args v]] (runs-to? (list* f args) v)) (partition 2 cases)))

(deftest int-conditions-lift-at-int
  (testing "an Int variable against a literal, in both orders"
    (a/defn icc-lt [i :- Int] Int (if (< i 0) (- 0 i) i))
    (a/defn icc-lt' [i :- Int] Int (if (< 0 i) i 0))
    (a/defn icc-gt [i :- Int] Int (if (> i 3) 3 i))
    (a/defn icc-gt' [i :- Int] Int (if (> 3 i) i 3))
    (a/defn icc-le [i :- Int] Int (if (<= i 3) 1 2))
    (a/defn icc-le' [i :- Int] Int (if (<= 3 i) 1 2))
    (a/defn icc-ge [i :- Int] Int (if (>= i 3) 1 2))
    (a/defn icc-ge' [i :- Int] Int (if (>= 3 i) 1 2))
    (a/defn icc-eq [i :- Int] Int (if (== i 7) 1 2))
    (a/defn icc-eq' [i :- Int] Int (if (== 7 i) 1 2))
    (is (runs 'icc-lt [-4] 4 [5] 5))
    (is (runs 'icc-lt' [-1] 0 [5] 5))
    (is (runs 'icc-gt [9] 3 [2] 2))
    (is (runs 'icc-gt' [-2] -2 [9] 3))
    (is (runs 'icc-le [3] 1 [4] 2))
    (is (runs 'icc-le' [3] 1 [2] 2))
    (is (runs 'icc-ge [3] 1 [2] 2))
    (is (runs 'icc-ge' [3] 1 [4] 2))
    (is (runs 'icc-eq [7] 1 [-7] 2))
    (is (runs 'icc-eq' [7] 1 [8] 2)))
  (testing "two Int variables"
    (a/defn icc-max [i :- Int, j :- Int] Int (if (< i j) j i))
    (is (runs 'icc-max [2 9] 9 [2 -5] 2 [-1 -1] -1)))
  (testing "the guard is the canonical Int proposition, so dite's branches carry it"
    (is (re-find #"dite" (value-str 'icc-lt)))
    (is (re-find #"Int\.decLt" (value-str 'icc-lt)))
    (is (re-find #"Int\.decLe" (value-str 'icc-le)))
    (is (re-find #"Int\.decEq" (value-str 'icc-eq)))))

(deftest literal-branches-take-the-if-s-type
  (a/defn icc-clamp0 [i :- Int] Int (if (< 0 i) i 0))
  (is (runs 'icc-clamp0 [5] 5 [-5] 0))
  (testing "nested ifs in the definition body take its declared type"
    (a/defn icc-sign [i :- Int] Int (if (< i 0) -1 (if (== i 0) 0 1)))
    (is (runs 'icc-sign [-3] -1 [0] 0 [8] 1))))

(deftest other-carriers-take-the-bool-path
  (a/defn icc-pick [b :- Bool] Nat (if (== b Bool.true) 1 2))
  (is (runs 'icc-pick ['true] 1 ['false] 2))
  (is (not (re-find #"dite" (value-str 'icc-pick)))))

(deftest nat-conditions-are-unchanged
  (a/defn icc-nclamp [n :- Nat] Nat (if (< n 3) n 3))
  (is (runs 'icc-nclamp [2] 2 [7] 3))
  (is (re-find #"Nat\.decLt" (value-str 'icc-nclamp))))
