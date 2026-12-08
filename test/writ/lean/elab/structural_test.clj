(ns writ.lean.elab.structural-test
  "Structural recursion compiled with brecOn (Lean
  Elab/PreDefinition/Structural): each definition is admitted by the kernel,
  its matcher and constructor equations exist and are generated without
  errors, and it computes by kernel reduction.  Ansatz runs the compiled
  Clojure functions where these tests ask the kernel to evaluate (writ has
  no code generation); calls on indexed vectors, which Ansatz runs on
  runtime vectors, are left out.

  Ported from Ansatz's test/ansatz/elab/structural_test.clj (Apache 2.0).
  See NOTICE."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is use-fixtures]]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.elab.eqns :as elab-eqns]
            [writ.lean.eqns :as eqns]
            [writ.lean.eqns-support :as s :refer [realize! evals-to?]]
            [writ.lean.inductive :as ind]
            [writ.lean.expr :as e]
            [writ.lean.state :as state]))

(use-fixtures :each s/with-init-session)

(defn- no-equation-errors?
  "Are fn's equations generated without errors (Lean getEqnsFor?)?"
  [fn-name]
  (let [env (elab-eqns/realize-eqns (s/env) (str fn-name))]
    (empty? (eqns/errors-for env (str fn-name)))))

(defn- value-str [n] (e/->string (:value (realize! n))))

(deftest recursive-matcher-brecon-is-kernel-checked-and-runs
  (binding [config/*lean-structural-matchers* true]
    (a/define-verified 'structuralNat '[^Nat n] 'Nat
      '(match n 0 0 (Nat.succ k) (Nat.succ (structuralNat k))))
    (is (evals-to? 'structuralNat 'Nat [4] 4))
    (is (str/includes? (value-str "structuralNat") "Nat.brecOn"))
    (is (some? (realize! "structuralNat.match_1")))
    (is (some? (realize! "structuralNat.eq_1")))
    (is (some? (realize! "structuralNat.eq_2")))
    (is (not (str/includes? (e/->string (:type (realize! "structuralNat.eq_2"))) "brecOn")))
    (is (no-equation-errors? 'structuralNat))
    (a/define-verified 'structuralNested '[^Nat n] 'Nat
      '(match n 0 0
              (Nat.succ k)
              (match k 0 1 (Nat.succ j) (structuralNested j))))
    (is (evals-to? 'structuralNested 'Nat [5] 1))
    (is (some? (realize! "structuralNested.eq_2")))
    (is (no-equation-errors? 'structuralNested))
    (a/define-verified 'structuralChanging '[^Nat m ^Nat n] 'Nat
      '(match n 0 m
              (Nat.succ k) (structuralChanging (Nat.succ m) k)))
    (is (evals-to? 'structuralChanging 'Nat [3 4] 7))
    (is (some? (realize! "structuralChanging.eq_2")))
    (a/define-verified 'structuralPoly '[S :- Type, xs :- (List S)] 'Nat
      '(match xs nil 0
              (List.cons h t) (Nat.succ (structuralPoly S t))))
    (is (evals-to? 'structuralPoly 'Nat ['Nat '(1 2 3)] 3))
    (a/define-verified 'structuralScrutinee '[^Nat n] 'Nat
      '(match n 0 0
              (Nat.succ k)
              (match (structuralScrutinee k)
                0 1 (Nat.succ j) j)))
    (is (evals-to? 'structuralScrutinee 'Nat [4] 0))
    (a/define-verified 'structuralLet '[^Nat n] 'Nat
      '(match n 0 0
              (Nat.succ k)
              (let [x (structuralLet k)] (Nat.succ x))))
    (is (evals-to? 'structuralLet 'Nat [4] 4))))

(deftest explicit-ih-shorthand-respects-local-shadowing
  (a/define-verified 'explicitIhShadow
    '[xs :- (List Nat)] 'Nat
    '(match-as xs (List Nat) Nat
               (nil 0)
               (cons [hd tl]
                     (let [ih_tail 7] ih_tail))))
  (is (evals-to? 'explicitIhShadow 'Nat ['(1 2 3)] 7))
  (a/define-verified 'explicitIhFnShadow
    '[xs :- (List Nat)] 'Nat
    '(match-as xs (List Nat) Nat
               (nil 0)
               (cons [hd tl] ((fn [ih_tail :- Nat] ih_tail) 8))))
  (is (evals-to? 'explicitIhFnShadow 'Nat ['(1 2 3)] 8))
  (a/define-verified 'explicitIhMatchShadow
    '[xs :- (List Nat)] 'Nat
    '(match-as xs (List Nat) Nat
               (nil 0)
               (cons [hd tl]
                     (match hd 0 0
                            (Nat.succ ih_tail) ih_tail))))
  (is (evals-to? 'explicitIhMatchShadow 'Nat ['(5 2 3)] 4)))

(deftest implicit-recursive-call-selects-structural-argument
  (a/define-verified 'implicitStructuralLength
    '[S :- Type :implicit, xs :- (List S)] 'Nat
    '(match xs nil 0
            (cons h t) (Nat.succ (implicitStructuralLength t))))
  (is (evals-to? 'implicitStructuralLength 'Nat ['Nat '(1 2 3)] 3))
  (is (some? (realize! "implicitStructuralLength.match_1")))
  (is (no-equation-errors? 'implicitStructuralLength)))

(deftest let-wrapped-match-uses-structural-compiler
  (a/define-verified 'wrappedListProbe '[xs :- (List Nat)] 'Nat
    '(let [z 0]
       (match xs nil z
              (cons h t) (Nat.succ (wrappedListProbe t)))))
  (is (evals-to? 'wrappedListProbe 'Nat ['(1 2 3)] 3))
  (is (some? (realize! "wrappedListProbe.match_1")))
  (is (some? (realize! "wrappedListProbe.eq_2")))
  (is (no-equation-errors? 'wrappedListProbe)))

(deftest explicit-ih-shorthand-uses-structural-matcher
  (a/define-verified 'explicitIhLength
    '[xs :- (List Nat)] 'Nat
    '(match-as xs (List Nat) Nat
               (nil 0)
               (cons [hd tl] (Nat.succ ih_tail))))
  (is (evals-to? 'explicitIhLength 'Nat ['(1 2 3)] 3))
  (is (str/includes? (value-str "explicitIhLength") "List.brecOn"))
  (is (some? (realize! "explicitIhLength.match_1")))
  (is (no-equation-errors? 'explicitIhLength)))

(deftest indexed-vector-recursion-has-checked-constructor-equations
  (reset! state/lean-env
          (ind/define-inductive (s/env) "IndexedLengthVec" '[a Type]
            [['nil [] [0]]
             ['cons '[n Nat x a xs (IndexedLengthVec a n)] ['(Nat.succ n)]]]
            :indices '[n Nat]))
  (a/define-verified 'indexedLength
    '[n :- Nat, v :- (IndexedLengthVec Nat n)] 'Nat
    '(match v nil 0
            (cons k x xs) (Nat.succ (indexedLength k xs))))
  (is (some? (realize! "indexedLength.match_1")))
  (is (some? (realize! "indexedLength.eq_1")))
  (is (some? (realize! "indexedLength.eq_2")))
  (is (no-equation-errors? 'indexedLength))
  (a/define-verified 'indexedLengthPoly
    '[S :- Type, n :- Nat, v :- (IndexedLengthVec S n)] 'Nat
    '(match v nil 0
            (cons k x xs) (Nat.succ (indexedLengthPoly S k xs))))
  (is (some? (realize! "indexedLengthPoly.eq_2")))
  (is (no-equation-errors? 'indexedLengthPoly))
  (reset! state/lean-env
          (ind/define-inductive (s/env) "TwoIndexedVec" '[a Type]
            [['nil [] [0 0]]
             ['cons '[n Nat m Nat x a xs (TwoIndexedVec a n m)]
              ['(Nat.succ n) '(Nat.succ m)]]]
            :indices '[n Nat m Nat]))
  (a/define-verified 'twoIndexedLength
    '[n :- Nat, m :- Nat, v :- (TwoIndexedVec Nat n m)] 'Nat
    '(match v nil 0
            (cons k l x xs) (Nat.succ (twoIndexedLength k l xs))))
  (is (some? (realize! "twoIndexedLength.eq_1")))
  (is (some? (realize! "twoIndexedLength.eq_2")))
  (is (no-equation-errors? 'twoIndexedLength)))

(deftest dependent-index-types-use-structural-matcher
  (reset! state/lean-env
          (ind/define-inductive (s/env) "StructuralFin" '[]
            [['zero '[n Nat] ['(Nat.succ n)]]
             ['succ '[n Nat i (StructuralFin n)] ['(Nat.succ n)]]]
            :indices '[n Nat]))
  (reset! state/lean-env
          (ind/define-inductive (s/env) "DependentIndexVec" '[]
            [['nil [] [0 '(StructuralFin.zero 0)]]
             ['cons '[n Nat i (StructuralFin (Nat.succ n))
                      xs (DependentIndexVec n i)]
              ['(Nat.succ n) '(StructuralFin.succ (Nat.succ n) i)]]]
            :indices '[n Nat i (StructuralFin (Nat.succ n))]))
  (a/define-verified 'dependentIndexLength
    '[n :- Nat, i :- (StructuralFin (Nat.succ n))
      v :- (DependentIndexVec n i)] 'Nat
    '(match v nil 0
            (cons k j xs) (Nat.succ (dependentIndexLength k j xs))))
  (is (some? (realize! "dependentIndexLength.match_1")))
  (is (some? (realize! "dependentIndexLength.eq_1")))
  (is (some? (realize! "dependentIndexLength.eq_2")))
  (is (no-equation-errors? 'dependentIndexLength))
  (a/define-verified 'dependentIndexLengthExtra
    '[n :- Nat, i :- (StructuralFin (Nat.succ n))
      v :- (DependentIndexVec n i)
      t :- (StructuralFin (Nat.succ n))] 'Nat
    '(match v nil 0
            (cons k j xs)
            (Nat.succ (dependentIndexLengthExtra k j xs j))))
  (is (some? (realize! "dependentIndexLengthExtra.eq_1")))
  (is (some? (realize! "dependentIndexLengthExtra.eq_2")))
  (is (no-equation-errors? 'dependentIndexLengthExtra)))

(deftest enclosing-forms-can-contain-the-structural-match
  (a/define-verified 'wrappedIfRec
    '[flag :- Bool, n :- Nat] 'Nat
    '(if flag
       (match n 0 0
              (Nat.succ k) (Nat.succ (wrappedIfRec flag k)))
       0))
  (is (evals-to? 'wrappedIfRec 'Nat [true 3] 3))
  (is (evals-to? 'wrappedIfRec 'Nat [false 3] 0))
  (is (some? (realize! "wrappedIfRec.match_1")))
  (is (some? (realize! "wrappedIfRec.eq_1")))
  (is (no-equation-errors? 'wrappedIfRec))
  (a/define-verified 'outerMatchRec
    '[flag :- Bool, n :- Nat] 'Nat
    '(match flag
       true (match n 0 0
                   (Nat.succ k) (Nat.succ (outerMatchRec flag k)))
       false 0))
  (is (evals-to? 'outerMatchRec 'Nat [true 3] 3))
  (is (evals-to? 'outerMatchRec 'Nat [false 3] 0))
  (is (some? (realize! "outerMatchRec.eq_1")))
  (is (no-equation-errors? 'outerMatchRec)))

(deftest structural-compiler-tries-later-matched-argument
  (a/define-verified 'trySecondArgRec
    '[m :- Nat, n :- Nat] 'Nat
    '(match m
       0 (match n 0 m
                (Nat.succ k) (trySecondArgRec (Nat.succ m) k))
       (Nat.succ j)
       (match n 0 m
              (Nat.succ k) (trySecondArgRec (Nat.succ m) k))))
  (is (evals-to? 'trySecondArgRec 'Nat [0 3] 3))
  (is (evals-to? 'trySecondArgRec 'Nat [2 3] 5))
  (is (some? (realize! "trySecondArgRec.match_1")))
  (is (some? (realize! "trySecondArgRec.eq_1")))
  (is (no-equation-errors? 'trySecondArgRec)))

(deftest unchanged-noninductive-parameters-stay-outside-motive
  (a/define-verified 'fixedFlagRec
    '[flag :- Bool, m :- Nat, n :- Nat] 'Nat
    '(match n 0 m
            (Nat.succ k) (fixedFlagRec flag (Nat.succ m) k)))
  (is (evals-to? 'fixedFlagRec 'Nat [true 3 4] 7))
  (is (evals-to? 'fixedFlagRec 'Nat [false 3 4] 7))
  (is (str/includes? (value-str "fixedFlagRec")
                     "Nat.brecOn.{(succ 0)} (fun : Nat => (forall : Nat, Nat))"))
  (is (some? (realize! "fixedFlagRec.eq_2")))
  (is (no-equation-errors? 'fixedFlagRec)))

(deftest nested-comparison-match-generalizes-with-elaboration-metavariables
  (a/define-verified 'nestedCmpRec '[n :- Nat, k :- Nat] 'Bool
    '(match n 0 false
            (Nat.succ j)
            (match (< k j)
              true (nestedCmpRec j k)
              false (match (== k j)
                      true true
                      false false))))
  (is (evals-to? 'nestedCmpRec 'Bool [4 1] true))
  (is (evals-to? 'nestedCmpRec 'Bool [1 2] false))
  (is (some? (realize! "nestedCmpRec.match_1")))
  (is (no-equation-errors? 'nestedCmpRec)))
