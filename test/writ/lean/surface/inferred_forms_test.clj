(ns writ.lean.surface.inferred-forms-test
  "The inferred surface forms, the Init-only half.  As in Lean, a statement
  names no types its operands already carry: a 2-arg comparison where a
  proposition is elaborated is the proposition (binrel%), in code it stays
  the Bool comparison; the pattern-form `match` infers the inductive type and
  the result type, and recursion is an ordinary call; `(pow x n)` takes x's
  type.  The kernel evaluates in place of Ansatz's compiled functions.  Left
  out: the well-founded merge (measure-guessed-for-the-pattern-form; writ has
  no well-founded recursion), ifp-app-len (proved by grind), and the checks of
  the compiled Var's equation-generation metadata (no code generation).

  Ported from Ansatz's test/ansatz/surface/inferred_forms_test.clj (Apache
  2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs :refer [runs-to?]]
            [writ.lean.expr :as e]
            [writ.lean.surface.elaborate :as el]))

(use-fixtures :once cs/isolated-session)

(deftest equality-in-proof-lambda-binder
  (is (a/deftheorem equality-lambda [b :- Bool, h :- (= b true)]
        (= b true) (exact ((fn [hh :- (= b true)] hh) h))))
  (is (a/deftheorem nested-equality-lambda [b :- Bool, h :- (= b true)]
        (= b true)
        (exact (((fn [x :- Bool] (fn [hh :- (= x true)] hh)) b) h))))
  (is (a/deftheorem equality-let-annotation [b :- Bool, h :- (= b true)]
        (= b true) (exact (let [hh :- (= b true) h] hh))))
  (is (a/deftheorem equality-forall-annotation [b :- Bool, h :- (= b true)]
        (forall [hh :- (= b true)] (= b true))
        (exact (fn [hh :- (= b true)] hh)))))

(deftest proof-local-let-aliases
  (is (a/deftheorem let-bool [b :- Bool, h :- (Eq Bool b true)]
        (Eq Bool b true)
        (exact (let [part b hp (Eq.trans (Eq.refl part) h)] hp))))
  (is (a/deftheorem let-in-proof-lambda [b :- Bool, h :- (= b true)]
        (= b true)
        (exact ((fn [x :- Bool, hx :- (= x true)]
                  (let [part x hp (Eq.trans (Eq.refl part) hx)] hp)) b h))))
  (is (a/deftheorem nested-proof-lets [b :- Bool, h :- (= b true)]
        (= b true)
        (exact (let [part b]
                 (let [alias part hp (Eq.trans (Eq.refl alias) h)] hp)))))
  (is (a/deftheorem typed-proof-lets [b :- Bool, h :- (= b true)]
        (= b true)
        (exact (let [part :- Bool b]
                 (let [hp :- (= part true) (Eq.trans (Eq.refl part) h)] hp))))))

(deftest local-type-aliases-in-proof-terms
  (is (a/deftheorem local-proposition-alias [b :- Bool, h :- (Eq Bool b true)]
        (Eq Bool b true)
        (exact (let [T (Eq Bool b true)] (let [hp T h] hp)))))
  (is (a/deftheorem local-list-type-alias [xs :- (List Bool)]
        (Eq (List Bool) xs xs)
        (exact (let [T (List Bool)] (Eq.refl ((fn [ys :- T] ys) xs))))))
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"let value type mismatch"
                        (a/theorem incompatible-local-proposition-alias [b :- Bool, h :- (Eq Bool b true)]
                                   False
                                   (exact (let [T False] (let [hp T h] hp)))))))

(deftest computational-lambda-body-keeps-bool-comparisons
  (a/defn comparison-lambda [n :- Nat] Bool ((fn [x :- Nat] (= x 1)) n))
  (is (runs-to? '(comparison-lambda 1) 'true))
  (is (runs-to? '(comparison-lambda 2) 'false))
  (a/defn comparison-proof-binder [n :- Nat, h :- (= n 1)] Bool
    ((fn [hh :- (= n 1)] (= n 1)) h))
  (is (a/deftheorem comparison-proof-binder-true [n :- Nat, h :- (= n 1)]
        (= (comparison-proof-binder n h) true) (simp [comparison-proof-binder h]))))

(defn- elab-str [form]
  (e/->string (el/elaborate (a/env) form)))

(deftest comparison-in-a-statement-is-a-proposition
  (is (re-find #"LE\.le" (elab-str '(forall [n Nat] (<= 0 n)))))
  (is (not (re-find #"Nat\.ble" (elab-str '(forall [n Nat] (<= 0 n))))))
  (is (re-find #"Eq\.\{1\} Int" (elab-str '(forall [x Int] (= (+ x 0) x)))))
  (is (re-find #"LT\.lt" (elab-str '(forall [n Nat] (Not (< n 0))))))
  (a/theorem ifp-le [n :- Nat] (<= 0 n) (omega))
  (a/theorem ifp-hyp [n :- Nat, h :- (<= 1 n)] (<= 1 (+ n n)) (omega))
  (a/theorem ifp-int [x :- Int] (= (+ x 0) x) (simp))
  (a/theorem ifp-not [n :- Nat] (Not (< n 0)) (omega))
  (a/theorem ifp-numerals [] (<= (+ 1 1) 3) (decide)))

(deftest comparison-in-code-stays-bool
  (a/defn ifp-small? [n :- Nat] Bool (< n 3))
  (a/defn ifp-clamp [n :- Nat] Nat (if (< n 3) n 3))
  (is (runs-to? '(ifp-small? 2) 'true))
  (is (runs-to? '(ifp-clamp 7) 3))
  (a/theorem ifp-small-2 [] (= (ifp-small? 2) true) (rfl)))

(deftest pattern-match-and-direct-recursion
  (a/defn ifp-len [l :- (List Nat)] Nat (match l nil 0 (cons hd tl) (+ 1 (ifp-len tl))))
  (a/defn ifp-lappend [xs :- (List Nat), ys :- (List Nat)] (List Nat)
    (match xs nil ys (cons hd tl) (cons hd (ifp-lappend tl ys))))
  (is (runs-to? '(ifp-len [1 2 3]) 3))
  (is (runs-to? '(ifp-lappend [1 2] [3 4]) [1 2 3 4]))
  (a/theorem ifp-len-nil [] (= (ifp-len nil) 0) (rfl))
  (a/theorem ifp-lappend-nil-right [xs :- (List Nat)]
             (= (ifp-lappend xs nil) xs)
             (induction xs)
             (all_goals (simp_all [ifp-lappend]))))

(deftest structural-recursion-with-varying-parameters
  (a/defn ifp-vary [j :- Nat, n :- Nat] Nat
    (match n 0 j (Nat.succ k) (ifp-vary (Nat.succ j) k)))
  (is (runs-to? '(ifp-vary 3 4) 7))
  (is (some? (a/realize-const! "ifp-vary.eq_2")))
  (a/theorem ifp-vary-zero [j :- Nat] (= (ifp-vary j 0) j) (rfl))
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

(deftest tactic-types-are-propositions
  (testing "a type given to `have` is elaborated as a type, as in Lean"
    (a/theorem ifp-have [n :- Nat, h :- (<= 1 n)] (<= 1 n)
               (have h2 (<= 1 n) h)
               (exact h2))
    (a/theorem ifp-have-bool [b :- Bool, h :- (= b true)] (= b true)
               (have h2 (= b true) h)
               (exact h2))))
