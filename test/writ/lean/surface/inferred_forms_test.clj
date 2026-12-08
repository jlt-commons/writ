(ns writ.lean.surface.inferred-forms-test
  "The inferred surface forms, the Init-only half.  As in Lean, a statement
  names no types its operands already carry: a 2-arg comparison where a
  proposition is elaborated is the proposition (binrel%), in code it stays
  the Bool comparison; the pattern-form `match` infers the inductive type and
  the result type, and recursion is an ordinary call; `(pow x n)` takes x's
  type.  The kernel evaluates in place of Ansatz's compiled functions; the
  tactic-proved theorems wait for tactics, and the well-founded merge for
  well-founded recursion.

  Ported from Ansatz's test/ansatz/surface/inferred_forms_test.clj (Apache
  2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs :refer [runs-to? evals-to?]]
            [writ.lean.expr :as e]
            [writ.lean.surface.elaborate :as el]))

(use-fixtures :once cs/isolated-session)

(deftest computational-lambda-body-keeps-bool-comparisons
  (a/defn comparison-lambda [n :- Nat] Bool ((fn [x :- Nat] (= x 1)) n))
  (is (runs-to? '(comparison-lambda 1) 'true))
  (is (runs-to? '(comparison-lambda 2) 'false)))

(defn- elab-str [form]
  (e/->string (el/elaborate (a/env) form)))

(deftest comparison-in-a-statement-is-a-proposition
  (is (re-find #"LE\.le" (elab-str '(forall [n Nat] (<= 0 n)))))
  (is (not (re-find #"Nat\.ble" (elab-str '(forall [n Nat] (<= 0 n))))))
  (is (re-find #"Eq\.\{\(succ 0\)\} Int" (elab-str '(forall [x Int] (= (+ x 0) x)))))
  (is (re-find #"LT\.lt" (elab-str '(forall [n Nat] (Not (< n 0)))))))

(deftest comparison-in-code-stays-bool
  (a/defn ifp-small? [n :- Nat] Bool (< n 3))
  (a/defn ifp-clamp [n :- Nat] Nat (if (< n 3) n 3))
  (is (runs-to? '(ifp-small? 2) 'true))
  (is (runs-to? '(ifp-clamp 7) 3)))

(deftest pattern-match-and-direct-recursion
  (a/defn ifp-len [l :- (List Nat)] Nat (match l nil 0 (cons hd tl) (+ 1 (ifp-len tl))))
  (a/defn ifp-lappend [xs :- (List Nat), ys :- (List Nat)] (List Nat)
    (match xs nil ys (cons hd tl) (cons hd (ifp-lappend tl ys))))
  (is (runs-to? '(ifp-len [1 2 3]) 3))
  (is (runs-to? '(ifp-lappend [1 2] [3 4]) [1 2 3 4]))
  (is (evals-to? '(ifp-len (List.nil Nat)) 0)))

(deftest structural-recursion-with-varying-parameters
  (a/defn ifp-vary [j :- Nat, n :- Nat] Nat
    (match n 0 j (Nat.succ k) (ifp-vary (Nat.succ j) k)))
  (is (runs-to? '(ifp-vary 3 4) 7))
  (is (some? (a/realize-const! "ifp-vary.eq_2")))
  (a/defn ifp-vary-scrutinee [j :- Nat, v :- Nat, n :- Nat] Nat
    (match n
      0 (+ j v)
      (Nat.succ k)
      (match (ifp-vary-scrutinee (Nat.succ j) v k)
        0 v
        (Nat.succ r) r)))
  (is (runs-to? '(ifp-vary-scrutinee 2 1 3) 3))
  (is (some? (a/realize-const! "ifp-vary-scrutinee.eq_2"))))

(deftest nested-structural-recursion
  (a/defn ^Nat ifp-pairs [^{:- (List Nat)} xs]
    (match xs nil 0 (cons h t) (match t nil 0 (cons h2 t2) (+ 1 (ifp-pairs t2)))))
  (is (runs-to? '(ifp-pairs [1 2 3 4 5]) 2)))

(deftest pow-takes-the-base-type
  (a/defn ifp-sq [n :- Nat] Nat (pow n 2))
  (is (runs-to? '(ifp-sq 7) 49))
  (is (re-find #"Nat\.pow" (elab-str '(forall [n Nat] (= (pow n 2) (* n n)))))))
