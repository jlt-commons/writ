(ns writ.lean.surface.binop-coercion-test
  "Lean's binop%/binrel% (Elab/Extra.lean): the max type of an arithmetic
  tree starts from the expected type and takes the maximum of the leaf types
  over the coercion order; Nat leaves in an Int tree are coerced,
  `↑n = @Nat.cast Int instNatCastInt n`.  Ansatz implements the Nat < Int
  part of the order.  The kernel evaluates in place of Ansatz's compiled
  functions.

  Ported from Ansatz's test/ansatz/surface/binop_coercion_test.clj (Apache
  2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs :refer [runs-to?]]
            [writ.lean.expr :as e]))

(use-fixtures :once cs/isolated-session)

(defn- body-string [nm] (e/->string (:value (cs/decl nm))))

(deftest the-declared-type-is-the-expected-type
  (testing "def f (n : Nat) : Int := n - 1 is ↑n - 1 at Int, as in Lean"
    (a/defn ^Int bc-pred [^Nat n] (- n 1))
    (let [s (body-string "bc-pred")]
      (is (re-find #"HSub\.hSub\.\{0, 0, 0\} Int Int Int" s))
      (is (re-find #"Nat\.cast\.\{0\} Int instNatCastInt" s)))
    (is (runs-to? '(bc-pred 0) -1))
    (is (runs-to? '(bc-pred 5) 4)))
  (testing "a Nat-valued subterm in an Int body: Int subtraction, so no Nat obligation"
    (a/defn ^Int bc-len [^{:- (List Nat)} xs] (- (List.length xs) 1))
    (is (runs-to? '(bc-len (List.nil Nat)) -1))
    (is (runs-to? '(bc-len [1 2]) 1)))
  (testing "through let, if and macroexpansion"
    (a/defn ^Int bc-let [^Nat n] (let [m (+ n 1)] (- m 5)))
    (is (runs-to? '(bc-let 1) -3))
    (a/defn ^Int bc-if [^Bool p ^Nat n] (if p (- n 1) 0))
    (is (runs-to? '(bc-if true 0) -1))))

(deftest a-nat-leaf-meets-an-int-leaf
  (a/defn ^Int bc-mix [^Nat n ^Int i] (+ n i))
  (is (runs-to? '(bc-mix 2 -5) -3))
  (testing "argument position: the parameter type is the expected type"
    (a/defn ^Int bc-id [^Int i] i)
    (a/defn ^Int bc-arg [^Nat n] (bc-id (- n 1)))
    (is (runs-to? '(bc-arg 0) -1))))

(deftest relations-analyse-both-operands
  (a/defn ^Bool bc-lt [^Nat n ^Int i] (< n i))
  (is (runs-to? '(bc-lt 2 -5) 'false))
  (is (runs-to? '(bc-lt 2 5) 'true))
  (a/defn ^Int bc-max [^Nat n ^Int i] (if (< n i) i 0))
  (is (runs-to? '(bc-max 2 -5) 0))
  (is (runs-to? '(bc-max 2 5) 5))
  (testing "in a proposition, (<= 0 (+ n i)) is at Int with n coerced"
    (a/theorem bc-prop [n :- Nat, i :- Int, h :- (= i 3)] (<= 0 (+ n i)) (omega))
    (is (cs/has? "bc-prop"))))

(deftest nat-trees-are-unchanged
  (a/defn ^Nat bc-nat [^Nat a ^Nat b] (+ a (* 2 b)))
  (is (re-find #"HAdd\.hAdd\.\{0, 0, 0\} Nat Nat Nat" (body-string "bc-nat")))
  (is (not (re-find #"Nat\.cast" (body-string "bc-nat")))))
