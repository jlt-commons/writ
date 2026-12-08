(ns writ.lean.meta.kabstract-test
  "kabstract (Lean Meta/KAbstract.lean): every child of an expression is
  visited, occurrences are selected by position, and an excluded match
  rolls its metavariable assignments back.  The rw tests of the same
  Ansatz file go through the tactic layer and are not here.

  Ported from Ansatz's test/ansatz/rewrite_projection_test.clj (Apache
  2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest is]]
            [writ.lean.test-env :as test-env]
            [writ.lean.expr :as e]
            [writ.lean.inductive-support :as s :refer [n c ap l1 type0 nat pi]]
            [writ.lean.meta :as meta]
            [writ.lean.tc :as tc]
            [writ.lean.meta.kabstract :as ka]))

(def ^:private env*
  ;; structure RewriteOut where wv : Nat, ok : Bool
  (delay (s/define-inductive @test-env/env [] 0
           [["RewriteOut" type0 [["RewriteOut.mk" (pi [wv nat ok (c "Bool")] (c "RewriteOut"))]]]])))

(deftest abstraction-traverses-all-expression-children
  (let [st (tc/mk-tc-state @env*)
        p (e/lit-nat 9)
        succ (c "Nat.succ")
        add (c "Nat.add")
        ctor (c "RewriteOut.mk")
        flag (c "Bool.true")
        x (n "x")
        eq (fn [a b] (ap (c "Eq" l1) nat a b))
        cases [[(e/proj (n "RewriteOut") 0 (ap ctor p flag))
                (e/proj (n "RewriteOut") 0 (ap ctor (e/bvar 0) flag))]
               [(e/mdata {} (e/app succ p)) (e/mdata {} (e/app succ (e/bvar 0)))]
               [(e/let' x nat p (e/app succ (e/bvar 0)))
                (e/let' x nat (e/bvar 0) (e/app succ (e/bvar 0)))]
               [(e/lam x nat p :default) (e/lam x nat (e/bvar 1) :default)]
               [(e/forall' x nat (eq p (e/bvar 0)) :default)
                (e/forall' x nat (eq (e/bvar 1) (e/bvar 0)) :default)]]]
    (doseq [[input expected] cases]
      (is (= expected (ka/kabstract st input p))))
    (let [pair (ap add p p)]
      (is (= (ap add p (e/bvar 0)) (ka/kabstract st pair p {:occs {:pos [2]}})))
      (is (= (ap add (e/bvar 0) p) (ka/kabstract st pair p {:occs {:neg [2]}}))))))

(deftest excluded-occurrence-rolls-back-metavariables
  (let [st (tc/mk-tc-state @env*)
        succ (c "Nat.succ")
        mctx (atom (meta/add-expr-mvar-decl meta/empty-context 100 nat {}))
        input (ap (c "Nat.add") (e/app succ (e/lit-nat 1)) (e/app succ (e/lit-nat 2)))
        output (ka/kabstract st input (e/app succ (e/mvar 100)) {:mctx mctx :occs {:pos [2]}})]
    (is (= (ap (c "Nat.add") (e/app succ (e/lit-nat 1)) (e/bvar 0)) output))
    (is (= (e/lit-nat 2) (meta/expr-assignment @mctx 100)))))

(deftest mismatching-subterm-does-not-block-later-match
  (let [st (tc/mk-tc-state @env*)
        succ (c "Nat.succ")
        first-term (e/app succ (e/lit-nat 1))
        pattern (e/app succ (e/lit-nat 2))]
    (is (= (ap (c "Nat.add") first-term (e/bvar 0))
           (ka/kabstract st (ap (c "Nat.add") first-term pattern) pattern)))))
