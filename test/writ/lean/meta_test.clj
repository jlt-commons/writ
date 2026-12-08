(ns writ.lean.meta-test
  "The metavariable context, zonking, checked assignment, and the meta
  layer's inference, whnf and unification with metavariables.  The
  tactic-level tests (proof states, extract parity, apply/exact/induction)
  wait for the tactics.

  Ported from Ansatz's test/ansatz/meta_test.clj (Apache 2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.init-env :as init]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.meta :as meta]
            [writ.lean.name :as name]
            [writ.lean.reduce :as red]
            [writ.lean.tc :as tc]))

(deftest assigned-metavariable-scan-handles-deep-and-shared-expressions
  (let [mv (e/mvar 7001)
        f (e/fvar 7002)
        deep (reduce (fn [x _] (e/app f x)) mv (range 10000))
        shared (reduce (fn [x _] (e/app x x)) mv (range 50))
        assigned (meta/assign-expr meta/empty-context 7001 (e/lit-nat 0))
        delayed (meta/assign-delayed meta/empty-context 7001 [] 7003)]
    (is (not (meta/has-assigned-mvar? meta/empty-context deep)))
    (is (meta/has-assigned-mvar? assigned deep))
    (is (not (meta/has-assigned-mvar? meta/empty-context shared)))
    (is (meta/has-assigned-mvar? delayed shared))
    (is (not (meta/has-assigned-mvar? assigned (e/lit-nat 0))))))

(deftest zonk-instantiates-expression-and-level-mvars
  (testing "direct expression and level assignments are chased together"
    (let [u (lvl/mvar 10)
          ty (e/sort' u)
          value (e/const' (name/from-string "Nat") [u])
          mctx (-> meta/empty-context
                   (meta/add-level-mvar-decl 10)
                   (meta/add-expr-mvar-decl 1 ty {})
                   (meta/assign-level 10 lvl/zero)
                   (meta/assign-expr 1 value))
          zonked (meta/zonk-expr mctx (e/mvar 1))]
      (is (= (e/const' (name/from-string "Nat") [lvl/zero])
             zonked))
      (is (meta/closed-expr? mctx zonked)))))

(deftest universe-only-metavariable-remains-visible-to-dag-scans
  (let [u (lvl/mvar 10)
        term (e/sort' u)
        mctx (meta/add-level-mvar-decl meta/empty-context 10)]
    (is (empty? (meta/collect-expr-mvars term)))
    (is (= [10] (meta/unassigned-level-mvars mctx term)))
    (is (not (meta/closed-expr? mctx term)))
    (is (meta/closed-expr? (meta/assign-level mctx 10 lvl/zero) term))))

(deftest delayed-assignment-expands-when-pending-is-ground
  (testing "a delayed assignment rebinds its fvars once the pending mvar is solved"
    (let [mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 (e/sort' lvl/zero) {})
                   (meta/add-expr-mvar-decl 2 (e/sort' lvl/zero) {})
                   (meta/assign-delayed 1 [(e/fvar 42)] 2)
                   (meta/assign-expr 2 (e/fvar 42)))
          expr (e/app (e/mvar 1) (e/lit-nat 7))]
      (is (= (e/lit-nat 7) (meta/zonk-expr mctx expr))))))

(deftest lean-shaped-metacontext-queries
  (testing "depth gates expression and universe mvar assignability"
    (let [mctx (-> meta/empty-context
                   (meta/add-level-mvar-decl 10)
                   (meta/add-expr-mvar-decl 1 (e/sort' lvl/zero) {}))]
      (is (meta/expr-assignable? mctx 1))
      (is (meta/level-assignable? mctx 10))
      (is (not (meta/expr-assignable? (meta/inc-depth mctx) 1)))
      (is (not (meta/level-assignable? (meta/with-level-assign-depth mctx 1) 10)))))

  (testing "assigned and assignable scans see expression and level mvars"
    (let [u (lvl/mvar 10)
          expr (e/app (e/mvar 1) (e/sort' u))
          mctx (-> meta/empty-context
                   (meta/add-level-mvar-decl 10)
                   (meta/add-expr-mvar-decl 1 (e/sort' lvl/zero) {})
                   (meta/assign-expr 1 (e/lit-nat 3)))]
      (is (meta/has-assigned-mvar? mctx expr))
      (is (meta/has-assignable-mvar? mctx expr))
      (is (not (meta/has-assignable-mvar? (meta/inc-depth mctx) (e/mvar 1)))))))

(deftest checked-expression-assignment-accepts-well-typed-local-values
  (let [prop (e/sort' lvl/zero)
        lctx {42 {:tag :local :id 42 :name "h" :type prop}}
        mctx (-> meta/empty-context
                 (meta/add-expr-mvar-decl 1 prop lctx)
                 (meta/checked-assign-expr 1 (e/fvar 42) {:env (env/empty-env)}))]
    (is (= (e/fvar 42) (meta/expr-assignment mctx 1)))))

(deftest checked-expression-assignment-rejects-cycles-and-escaping-fvars
  (let [prop (e/sort' lvl/zero)
        mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop {})]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cyclic"
                          (meta/checked-assign-expr mctx 1 (e/mvar 1))))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"outside"
                          (meta/checked-assign-expr mctx 1 (e/fvar 99))))))

(deftest checked-expression-assignment-respects-depth-and-unification-kind
  (let [prop (e/sort' lvl/zero)
        mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop {})
        nested (meta/inc-depth mctx)]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"current depth"
                          (meta/checked-assign-expr nested 1 prop))))
  (let [prop (e/sort' lvl/zero)
        mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop {}
                                      {:kind :syntheticOpaque})]
    (is (meta/checked-assign-expr mctx 1 prop))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"unification"
                          (meta/checked-assign-expr mctx 1 prop {:unification? true})))))

(deftest checked-universe-assignment-respects-depth-and-occurs-check
  (let [mctx (meta/add-level-mvar-decl meta/empty-context 10)]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cyclic"
                          (meta/checked-assign-level mctx 10 (lvl/succ (lvl/mvar 10)))))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"current depth"
                          (meta/checked-assign-level
                           (meta/with-level-assign-depth mctx 1) 10 lvl/zero)))))

(deftest meta-level-defeq-assigns-through-metacontext
  (testing "level unification records checked assignments"
    (let [mctx (meta/add-level-mvar-decl meta/empty-context 10)
          solved (meta/is-level-def-eq mctx (lvl/succ (lvl/mvar 10))
                                       (lvl/succ lvl/zero))]
      (is solved)
      (is (= lvl/zero (meta/level-assignment solved 10)))))

  (testing "failed assignments leave the original persistent context unchanged"
    (let [mctx (meta/add-level-mvar-decl meta/empty-context 10)]
      (is (nil? (meta/is-level-def-eq mctx (lvl/mvar 10)
                                      (lvl/succ (lvl/mvar 10)))))
      (is (nil? (meta/level-assignment mctx 10))))))

(deftest instantiate-mvar-declaration-mvars
  (testing "assigned mvars are instantiated inside declaration types and local contexts"
    (let [u (lvl/mvar 10)
          prop (e/sort' lvl/zero)
          lctx {42 {:tag :local :id 42 :name "h" :type (e/mvar 2)}}
          mctx (-> meta/empty-context
                   (meta/add-level-mvar-decl 10)
                   (meta/add-expr-mvar-decl 1 (e/sort' u) lctx)
                   (meta/add-expr-mvar-decl 2 prop {})
                   (meta/assign-level 10 lvl/zero)
                   (meta/assign-expr 2 prop)
                   (meta/instantiate-mvar-decl-mvars 1))
          decl (meta/expr-decl mctx 1)]
      (is (= prop (:type decl)))
      (is (= prop (get-in decl [:lctx 42 :type]))))))

(deftest meta-infer-type-accepts-expression-metavariables
  (testing "unassigned mvars infer from their metacontext declarations"
    (let [prop (e/sort' lvl/zero)
          mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop {})
          st (tc/mk-tc-state (env/empty-env))]
      (is (= prop (meta/infer-type mctx st (e/mvar 1))))))

  (testing "assigned mvars are instantiated before inference"
    (let [prop (e/sort' lvl/zero)
          lctx (red/lctx-add-local (red/empty-lctx) 42 "p" prop)
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 prop lctx)
                   (meta/assign-expr 1 (e/fvar 42)))
          st (tc/mk-tc-state-with-locals (env/empty-env) lctx)]
      (is (= prop (meta/infer-type mctx st (e/mvar 1)))))))

(deftest meta-infer-type-is-lean-like-shape-inference
  (testing "application through an mvar function infers the instantiated codomain"
    (let [prop (e/sort' lvl/zero)
          fn-type (e/forall' "p" prop prop :default)
          lctx (red/lctx-add-local (red/empty-lctx) 42 "p" prop)
          mctx (meta/add-expr-mvar-decl meta/empty-context 1 fn-type lctx)
          st (tc/mk-tc-state-with-locals (env/empty-env) lctx)]
      (is (= prop (meta/infer-type mctx st (e/app (e/mvar 1) (e/fvar 42)))))))

  (testing "as in Lean Meta.inferType, application arguments are not fully checked"
    (let [prop (e/sort' lvl/zero)
          fn-type (e/forall' "p" prop prop :default)
          mctx (meta/add-expr-mvar-decl meta/empty-context 1 fn-type {})
          st (tc/mk-tc-state (env/empty-env))]
      (is (= prop (meta/infer-type mctx st (e/app (e/mvar 1) prop)))))))

(deftest meta-whnf-treats-unassigned-mvars-as-stuck
  (let [prop (e/sort' lvl/zero)
        mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop {})
        st (tc/mk-tc-state (env/empty-env))
        id-lam (e/lam "x" prop (e/bvar 0) :default)]
    (is (= (e/mvar 1)
           (meta/whnf mctx st (e/app id-lam (e/mvar 1)))))))

(deftest meta-defeq-assigns-expression-metavariables
  (testing "expression unification assigns through the checked metacontext boundary"
    (let [prop (e/sort' lvl/zero)
          lctx (red/lctx-add-local (red/empty-lctx) 42 "h" prop)
          mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop lctx)
          st (tc/mk-tc-state-with-locals (env/empty-env) lctx)
          solved (meta/is-def-eq mctx st (e/mvar 1) (e/fvar 42))]
      (is solved)
      (is (= (e/fvar 42) (meta/expr-assignment solved 1)))))

  (testing "synthetic opaque goals are not assigned by unification"
    (let [prop (e/sort' lvl/zero)
          lctx (red/lctx-add-local (red/empty-lctx) 42 "h" prop)
          mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop lctx
                                        {:kind :syntheticOpaque})
          st (tc/mk-tc-state-with-locals (env/empty-env) lctx)]
      (is (nil? (meta/is-def-eq mctx st (e/mvar 1) (e/fvar 42))))
      (is (nil? (meta/expr-assignment mctx 1)))))

  (testing "synthetic opaque mvars can be assigned under the refine' scope"
    (let [prop (e/sort' lvl/zero)
          lctx (red/lctx-add-local (red/empty-lctx) 42 "h" prop)
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 prop lctx {:kind :syntheticOpaque})
                   (meta/with-synthetic-opaque-assignment true))
          st (tc/mk-tc-state-with-locals (env/empty-env) lctx)
          solved (meta/is-def-eq mctx st (e/mvar 1) (e/fvar 42))]
      (is solved)
      (is (= (e/fvar 42) (meta/expr-assignment solved 1))))))

(deftest meta-defeq-assigns-miller-patterns
  (testing "unification can solve ?m x := x under a freshly opened binder"
    (let [prop (e/sort' lvl/zero)
          fn-type (e/forall' "x" prop prop :default)
          lhs (e/forall' "x" prop
                         (e/app (e/mvar 1) (e/bvar 0))
                         :default)
          rhs (e/forall' "x" prop (e/bvar 0) :default)
          mctx (meta/add-expr-mvar-decl meta/empty-context 1 fn-type {})
          st (tc/mk-tc-state (env/empty-env))
          solved (meta/is-def-eq mctx st lhs rhs)]
      (is solved)
      (is (= (e/lam "x" prop (e/bvar 0) :default)
             (meta/expr-assignment solved 1))))))

(deftest meta-defeq-prefers-natural-over-synthetic
  (testing "when unifying synthetic with natural, assign the natural mvar"
    (let [prop (e/sort' lvl/zero)
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 prop {} {:kind :synthetic})
                   (meta/add-expr-mvar-decl 2 prop {}))
          st (tc/mk-tc-state (env/empty-env))
          solved (meta/is-def-eq mctx st (e/mvar 1) (e/mvar 2))]
      (is solved)
      (is (= (e/mvar 1) (meta/expr-assignment solved 2)))
      (is (nil? (meta/expr-assignment solved 1))))))

(deftest expr-dependency-is-conservative-over-unassigned-mvars
  (testing "assigned mvars are followed and unassigned mvars may depend on their local context"
    (let [prop (e/sort' lvl/zero)
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 prop {42 {:tag :local :id 42 :name "x" :type prop}})
                   (meta/add-expr-mvar-decl 2 prop {})
                   (meta/assign-expr 2 (e/fvar 7)))]
      (is (meta/expr-depends-on? mctx (e/mvar 1) 42))
      (is (meta/expr-depends-on? mctx (e/mvar 2) 7))
      (is (not (meta/expr-depends-on? mctx (e/mvar 1) 99))))))

(deftest collect-mvars-and-dependencies
  (testing "expr-mvars instantiates direct assignments and follows delayed assignments"
    (let [prop (e/sort' lvl/zero)
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 prop {})
                   (meta/add-expr-mvar-decl 2 prop {})
                   (meta/add-expr-mvar-decl 3 prop {})
                   (meta/assign-expr 1 (e/mvar 2))
                   (meta/assign-delayed 2 [(e/fvar 42)] 3))]
      (is (= [2 3] (meta/expr-mvars mctx (e/mvar 1))))
      (is (= [3] (meta/expr-mvars-no-delayed mctx (e/mvar 1))))))

  (testing "mvar dependencies inspect declaration types and local contexts"
    (let [prop (e/sort' lvl/zero)
          lctx {42 {:tag :local :id 42 :name "x" :type (e/mvar 3)}}
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 (e/mvar 2) lctx)
                   (meta/add-expr-mvar-decl 2 prop {})
                   (meta/add-expr-mvar-decl 3 prop {}))]
      (is (= [2 3] (meta/mvar-dependencies mctx 1)))
      (is (= [1 2 3] (meta/expr-mvar-dependencies mctx (e/mvar 1)))))))

(deftest occurs-check-follows-delayed-assignments
  (testing "?m := f ?d is cyclic when ?d's delayed pending mvar is ?m"
    (let [prop (e/sort' lvl/zero)
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 prop {})
                   (meta/add-expr-mvar-decl 2 (e/forall' "h" prop prop :default) {})
                   (meta/assign-delayed 2 [(e/fvar 42)] 1))
          value (e/app (e/mvar 2) (e/lit-nat 0))]
      (is (meta/expr-occurs? mctx 1 value))
      (is (not (meta/expr-occurs? mctx 3 value)))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cyclic"
                            (meta/checked-assign-expr mctx 1 value))))))

(deftest meta-defeq-retries-other-mvar-when-preferred-side-is-opaque
  (testing "?opaque =?= ?natural assigns the natural mvar to the opaque goal"
    (let [prop (e/sort' lvl/zero)
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 prop {} {:kind :syntheticOpaque})
                   (meta/add-expr-mvar-decl 2 prop {}))
          st (tc/mk-tc-state (env/empty-env))
          solved (meta/is-def-eq mctx st (e/mvar 1) (e/mvar 2))]
      (is solved)
      (is (= (e/mvar 1) (meta/expr-assignment solved 2)))
      (is (nil? (meta/expr-assignment solved 1))))))

(deftest inc-depth-freezes-outer-level-mvars-by-default
  (testing "Lean incDepth parity: nested problems must not assign outer level mvars"
    (let [mctx (meta/add-level-mvar-decl meta/empty-context 10)]
      (is (not (meta/level-assignable? (meta/inc-depth mctx) 10)))
      (is (meta/level-assignable? (meta/inc-depth mctx true) 10)))))

(deftest delayed-abstraction-wrapper-survives-until-mvars-are-solved
  (testing "zonk keeps the abstract-fvars wrapper while an mvar inside is open"
    (let [prop (e/sort' lvl/zero)
          lctx {42 {:tag :local :id 42 :name "x" :type prop}}
          mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop lctx)
          wrapped (e/lam "x" prop (meta/abstract-fvars (e/mvar 1) [42]) :default)]
      ;; the wrapper must not be dropped while ?1 is unassigned: a later
      ;; solution mentioning x would otherwise escape the binder
      (is (= wrapped (meta/zonk-expr mctx wrapped)))
      ;; once ?1 := x, zonking abstracts x into the binder
      (let [mctx (meta/assign-expr mctx 1 (e/fvar 42))]
        (is (= (e/lam "x" prop (e/bvar 0) :default)
               (meta/zonk-expr mctx wrapped)))))))

(deftest legacy-kind-spelling-is-canonicalized
  (let [prop (e/sort' lvl/zero)
        mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop {}
                                      {:kind :synthetic-opaque})]
    (is (= :syntheticOpaque (:kind (meta/expr-decl mctx 1))))
    (is (not (meta/expr-unification-assignable? mctx 1)))))

(deftest checked-assignment-rejects-nested-mvar-with-larger-context
  (testing "Lean checkMVar analogue: ?m := f ?n needs lctx(?n) ⊆ lctx(?m)"
    (let [prop (e/sort' lvl/zero)
          wide-lctx {42 {:tag :local :id 42 :name "x" :type prop}}
          mctx (-> meta/empty-context
                   (meta/add-expr-mvar-decl 1 prop {})
                   (meta/add-expr-mvar-decl 2 prop wide-lctx))]
      ;; ?2 could later be solved with x, which ?1 must never mention
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"nested metavariable context"
                            (meta/checked-assign-expr mctx 1 (e/mvar 2))))
      ;; under a delayed-abstraction wrapper the abstracted fvars are in scope
      (is (meta/checked-assign-expr
           mctx 1 (e/lam "x" prop (meta/abstract-fvars (e/mvar 2) [42]) :default))))))

(deftest zonk-beta-reduces-only-assigned-metavariable-heads
  (let [nat (e/const' (name/from-string "Nat") [])
        identity (e/lam "x" nat (e/bvar 0) :default)
        x (e/lit-nat 7)
        ctx #(meta/assign-expr meta/empty-context 1 %)]
    (testing "direct, chained and nested assigned heads"
      (is (= x (meta/zonk-expr (ctx identity) (e/app (e/mvar 1) x))))
      (is (= x (meta/zonk-expr (meta/assign-expr (ctx (e/mvar 2)) 2 identity)
                               (e/app (e/mvar 1) x))))
      (is (= x (meta/zonk-expr (ctx identity)
                               (e/app (e/mvar 1) (e/app (e/mvar 1) x))))))
    (testing "multiple binders, partial application and extra arguments"
      (let [first-arg (e/lam "x" nat (e/lam "y" nat (e/bvar 1) :default) :default)]
        (is (= x (meta/zonk-expr (ctx first-arg) (e/app* (e/mvar 1) x (e/lit-nat 8)))))
        (is (= (e/lam "y" nat x :default)
               (meta/zonk-expr (ctx first-arg) (e/app (e/mvar 1) x)))))
      ;; apply_beta does not iterate reduction on a function returned by substitution.
      (is (= (e/app identity x)
             (meta/zonk-expr (ctx identity) (e/app* (e/mvar 1) identity x)))))
    (testing "let and metadata heads are consumed by apply_beta"
      (is (= x (meta/zonk-expr (ctx (e/let' "f" (e/arrow nat nat) identity (e/bvar 0)))
                               (e/app (e/mvar 1) x))))
      (is (= x (meta/zonk-expr (ctx (e/mdata {} identity)) (e/app (e/mvar 1) x)))))
    (testing "literal lambda applications remain intact even when an argument changes"
      (let [redex (e/app identity (e/mvar 1))]
        (is (= (e/app identity x) (meta/zonk-expr (ctx x) redex)))))))

(deftest eta-on-a-long-application-spine-does-not-overflow
  ;; `fun x => g ?n x =?= f 0 … 0`: the eta step types `f 0 … 0` iteratively over its spine
  (let [env @init/env
        nat (e/const' (name/from-string "Nat") [])
        n 20000
        f-ty (reduce (fn [t _] (e/arrow nat t)) (e/arrow nat nat) (range n))
        st (tc/attach-lctx (tc/mk-tc-state env)
                           {9101 {:tag :local :id 9101 :name "f" :type f-ty}
                            9102 {:tag :local :id 9102 :name "g" :type (e/arrow nat (e/arrow nat nat))}})
        mctx (meta/add-expr-mvar-decl meta/empty-context 1 nat (:lctx st))
        lam (e/lam "x" nat (e/app* (e/fvar 9102) (e/mvar 1) (e/bvar 0)) :default)
        app (reduce (fn [x _] (e/app x (e/lit-nat 0))) (e/fvar 9101) (range n))]
    (is (nil? (meta/is-def-eq mctx st lam app)))))
