(ns writ.lean.elab-expected-type-test
  "Positions that determine a term's type; Lean reference:
  test/lean/expected_type_positions.lean.  Ansatz runs the compiled
  functions; here the kernel evaluates them (core-support/evals-to?).

  Ported from Ansatz's test/ansatz/elab_expected_type_test.clj (Apache 2.0).
  See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs :refer [evals-to?]]))

(use-fixtures :once cs/isolated-session)

(defn- proves [params goal tactics]
  (a/prove-theorem (gensym "expected_type_") params goal tactics)
  true)

(deftest nested-match-has-its-own-result-type
  (testing "a match under a constructor is not at the enclosing match's result type"
    (a/defn et-pick [o :- (Option Bool), u :- Nat, e :- Nat] (Option Nat)
      (match o (some v) (Option.some Nat (match v true u false e)) none (Option.none Nat)))
    (is (evals-to? '(et-pick (Option.some Bool true) 5 7) '(Option.some Nat 5)))
    (is (evals-to? '(et-pick (Option.some Bool false) 5 7) '(Option.some Nat 7)))
    (is (evals-to? '(et-pick (Option.none Bool) 5 7) '(Option.none Nat))))
  (testing "a match in tail position is"
    (a/defn et-keep [o :- (Option Bool), u :- Nat] (Option Nat)
      (match o (some v) (match v true (Option.some Nat u) false (Option.none Nat))
             none (Option.none Nat)))
    (is (evals-to? '(et-keep (Option.some Bool true) 4) '(Option.some Nat 4)))
    (is (evals-to? '(et-keep (Option.some Bool false) 4) '(Option.none Nat)))
    (is (evals-to? '(et-keep (Option.none Bool) 4) '(Option.none Nat)))))

(deftest explicit-result-for-an-intermediate-match
  (a/defn et-head [b :- Bool] Nat
    (match (match-as b Bool (List Nat)
                     (true nil)
                     (false [4]))
      nil 7
      (cons x _) x))
  (is (evals-to? '(et-head true) 7))
  (is (evals-to? '(et-head false) 4)))

(deftest ambiguous-empty-list-result
  (let [body (fn [inner] (list 'match inner nil 7 '(cons x _) 9))]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cannot infer the result type.*match-as"
                          (a/define-verified 'et-ambiguous '[b :- Bool] 'Nat
                            (body '(match b true nil false [])))))
    (a/define-verified 'et-annotated '[b :- Bool] 'Nat
      (body '(match-as b Bool (List Nat) (true nil) (false []))))
    (is (evals-to? '(et-annotated true) 7))
    (is (evals-to? '(et-annotated false) 7))))

(deftest apply-numeral-takes-the-goal-type
  (is (proves '[] '(Exists (fn [n :- Nat] (= Nat n n))) '[(apply (Exists.intro 0)) (rfl)]))
  (is (proves '[] '(Exists (fn [n :- Int] (= Int n n))) '[(apply (Exists.intro 0)) (rfl)])
      "the Nat default waits until apply has matched the goal")
  (is (proves '[] '(Exists (fn [n :- Int] (= Int n 3))) '[(apply (Exists.intro 3)) (rfl)])))

(deftest negative-numerals-are-never-nat-literals
  ;; A kernel Nat literal is a natural number: a negative surface integer is `-n` at the
  ;; position's type, Int when nothing fixes one.
  (testing "at a typed position"
    (a/defn et-dec3 [x :- Int] Int (+ x -3))
    (is (evals-to? '(et-dec3 5) '(Int.ofNat 2)))
    (a/defn et-neg-body [x :- Int] Int -7)
    (is (evals-to? '(et-neg-body 0) '(Int.negSucc 6)))
    (is (proves '[x :- Int] '(= Int (+ x -1) (- x 1)) '[(omega)])))
  (testing "a comparison of two numerals runs at Int"
    (a/defn et-neg-cmp [x :- Int] Bool (< -2 -1))
    (is (evals-to? '(et-neg-cmp 0) 'true)))
  (testing "at Nat it is an error, not a literal"
    (is (thrown? Exception (a/defn et-neg-nat [x :- Nat] Nat -1)))))
