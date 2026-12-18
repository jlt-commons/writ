(ns writ.lean.core-test
  "End to end through the front end: definitions in the style of Ansatz's own
  examples (a recursive function on Nat, a function by match on List, a
  structure, a mutual pair, an indexed inductive) are admitted by the kernel,
  evaluate as they should, and get their equation lemmas.

  Ported from the examples of Ansatz's test/ansatz/core_test.clj and
  examples_test.clj (Apache 2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.kernel.budget :as kb]
            [writ.lean.core-support :as cs :refer [evals-to? decl has?]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]))

(use-fixtures :once cs/isolated-session)


(deftest recursive-function-on-nat
  (a/defn ct-double [n :- Nat] Nat
    (match n 0 0 (Nat.succ k) (+ (ct-double k) 2)))
  (is (has? "ct-double"))
  (is (re-find #"brecOn" (e/->string (:value (decl "ct-double")))) "structural, through brecOn")
  (is (evals-to? '(ct-double 5) 10))
  (testing "its equation lemmas are realized on request and kernel-checked"
    (is (env/thm? (decl "ct-double.eq_1")))
    (is (env/thm? (decl "ct-double.eq_2")))
    (is (env/thm? (decl "ct-double.eq_def")))))

(deftest a-definition-unfolds-before-what-it-is-defined-with
  ;; writ-c7d.132: as Lean's addPreDefinitions, a definition's hints are `regular` one above
  ;; the highest definition its value uses, so the kernel's lazy delta unfolds it first. With
  ;; opaque hints it was unfolded last, and comparing `ct-sub n` with its own body evaluated
  ;; `n - 100000` on a free n, one Nat.succ of the literal at a time
  (a/defn ct-sub [n :- Nat] Nat (Nat.sub n 100000))
  (let [h (:hints (decl "ct-sub"))]
    (is (integer? h))
    (is (< (:hints (decl "Nat.sub")) h) "above what it uses"))
  (binding [kb/*heartbeats* (volatile! 5000)]
    (is (evals-to? '(fn [n :- Nat] (ct-sub n)) '(fn [n :- Nat] (Nat.sub n 100000))))))

(deftest function-by-match-on-list
  (a/defn ct-len [xs :- (List Nat)] Nat
    (match xs nil 0 (cons _ t) (+ (ct-len t) 1)))
  (is (evals-to? '(ct-len [1 2 3]) 3))
  (is (env/thm? (decl "ct-len.eq_1")))
  (is (env/thm? (decl "ct-len.eq_2")))
  (a/defn ct-head-or [xs :- (List Nat) d :- Nat] Nat
    (match xs nil d (cons h _) h))
  (is (evals-to? '(ct-head-or [] 9) 9))
  (is (evals-to? '(ct-head-or [4 5] 9) 4))
  (testing "a non-recursive definition's equations are split at its matcher"
    (is (env/thm? (decl "ct-head-or.eq_1")))
    (is (env/thm? (decl "ct-head-or.eq_2")))))

(deftest a-structure
  (a/structure CtPoint [] (x Nat) (y Nat))
  (is (has? "CtPoint.mk"))
  (is (has? "CtPoint.x"))
  (is (has? "CtPoint.mk.injEq"))
  (a/defn ct-sum [p :- CtPoint] Nat (+ (CtPoint.x p) (CtPoint.y p)))
  (is (evals-to? '(ct-sum (CtPoint.mk 3 4)) 7)))

(deftest a-mutual-pair
  (a/mutual
   (a/defn ct-even [n :- Nat] Bool (match n 0 true (Nat.succ k) (ct-odd k)))
   (a/defn ct-odd [n :- Nat] Bool (match n 0 false (Nat.succ k) (ct-even k))))
  (is (= ["ct-even" "ct-odd"] (mapv str (:all (decl "ct-even")))))
  (is (evals-to? '(ct-even 4) 'true))
  (is (evals-to? '(ct-odd 4) 'false))
  (is (env/thm? (decl "ct-even.eq_1"))))

(deftest an-indexed-inductive
  (a/inductive CtVec [α Type] :indices [n Nat]
    (nil :where [0])
    (cons [a α] [m Nat] [tail (CtVec α m)] :where [(+ m 1)]))
  (is (has? "CtVec.rec"))
  (is (has? "CtVec.brecOn"))
  (a/defn ct-vlen [m :- Nat v :- (CtVec Nat m)] Nat
    (match v (CtVec.nil) 0 (CtVec.cons a k t) (+ (ct-vlen k t) 1)))
  (is (has? "ct-vlen"))
  (is (evals-to? '(ct-vlen 2 (CtVec.cons Nat 7 1 (CtVec.cons Nat 8 0 (CtVec.nil Nat)))) 2)))

(deftest non-structural-recursion-is-refused
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"ct-loop"
                        (a/define-verified 'ct-loop '[n :- Nat] 'Nat '(ct-loop (+ n 1)))))
  (is (not (has? "ct-loop"))))
