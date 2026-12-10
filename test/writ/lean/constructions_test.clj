(ns writ.lean.constructions-test
  "The auxiliary constructions (casesOn, recOn, below, brecOn, noConfusion,
  ctorIdx, ctorElim) compared with Lean v4.33.1's export of the same
  declarations, test/writ/kernel/fixtures/constructions.ndjson.gz (the
  oracle, from test/lean/constructions.lean in Ansatz).  The frontend tests
  of Ansatz declare their inductives through the elaborator; here the same
  blocks go straight to the kernel's add-inductive and then through Lean's
  mkAuxConstructions sequence (writ.lean.inductive-support).  The Spin
  theorems Ansatz proves by (rfl) are proved by (rfl) in that env; its runs
  of the compiled spin-program are asked of the kernel.

  Ported from Ansatz's test/ansatz/constructions_test.clj (Apache 2.0).
  See NOTICE."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.kernel.export :as export]
            [writ.lean.attrs :as attrs]
            [writ.lean.core :as a]
            [writ.kernel.inductive :as kind]
            [writ.lean.test-env :as test-env]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.inductive-support :as s :refer [n c ap l1 prop type0 nat pi fun lookup]]
            [writ.lean.level :as lvl]
            [writ.lean.tc :as tc]
            [writ.lean.meta.constructions.brec-on :as brec]
            [writ.lean.meta.constructions.cases-on :as cases]
            [writ.lean.meta.constructions.ctor-idx :as ctor-idx]
            [writ.lean.meta.constructions.no-confusion :as nc]
            [writ.lean.meta.constructions.rec-on :as rec]
            [writ.lean.meta.constructions.util :as u]))

(def oracle
  (delay (reduce kind/add-item (env/empty-env)
                 (export/read-file "test/writ/kernel/fixtures/constructions.ndjson.gz"))))

(defn- compare-decl [out actual expected rename]
  (let [a (lookup out actual) b (lookup @oracle expected)]
    (is (some? a) (str "generated " actual))
    (is (some? b) (str "Lean oracle " expected))
    (when (and a b)
      (is (= (count (:level-params a)) (count (:level-params b))) actual)
      (let [levels (zipmap (:level-params a) (map lvl/param (:level-params b)))
            st (tc/mk-tc-state out)]
        (doseq [[label x y] [[:type (:type a) (:type b)] [:value (:value a) (:value b)]]]
          (let [x (s/rename-expr (e/instantiate-level-params x levels) rename)]
            (is (or (= x y) (tc/is-def-eq st x y)) (str expected " " label))))))))

(def ^:private fresh #(str/replace % "T10Fresh." ""))

(deftest init-and-nested-recursor-auxiliaries-match-lean
  (doseq [t ["Nat" "List" "Option" "Prod" "Bool" "Fin" "Or" "Eq" "T10Reference.Vec" "T10Reference.Rose"
             "T10Reference.Inf" "T10Reference.Tree" "T10Reference.Forest"]]
    (testing t
      (doseq [[suffix f] [["casesOn" cases/mk-cases-on] ["recOn" rec/mk-rec-on]]]
        (let [target (str "T10Fresh." t "." suffix)]
          (compare-decl (f @oracle t target) target (str t "." suffix) fresh))))))

(deftest below-and-brec-on-match-lean
  (doseq [t ["Nat" "List" "T10Reference.Rec" "T10Reference.Vec" "T10Reference.Rose"
             "T10Reference.Inf" "T10Reference.Tree" "T10Reference.Forest"]]
    (let [info (lookup @oracle t)
          recs (cons [(str t ".rec") (str t ".below") (str t ".brecOn")]
                     (when (= (str (first (:all info))) t)
                       (for [i (range (:num-nested info))]
                         [(str t ".rec_" (inc i)) (str t ".below_" (inc i)) (str t ".brecOn_" (inc i))])))]
      (doseq [[rn bn brn] recs]
        (let [below-target (str "T10Fresh." bn)
              brec-target (str "T10Fresh." brn)
              out (brec/mk-below-from-rec @oracle rn (:num-params info) below-target)
              out (brec/mk-brec-on-from-rec out rn (:num-params info) (vec (:all info)) brec-target)]
          (compare-decl out below-target bn fresh)
          (doseq [sfx [".go" "" ".eq"]]
            (compare-decl out (str brec-target sfx) (str brn sfx) fresh)))))))

(deftest no-confusion-matches-lean
  (doseq [t ["Nat" "List" "Option" "Prod" "Bool" "Fin" "T10Reference.Vec" "T10Reference.Rose" "T10Reference.Assoc"]]
    (let [nct (str "T10Fresh." t ".noConfusionType")
          out (nc/mk-no-confusion-type @oracle t nct)
          out (nc/mk-no-confusion-core-imp out t (str "T10Fresh." t ".noConfusion") nct)]
      (doseq [sfx ["noConfusionType" "noConfusion"]]
        (compare-decl out (str "T10Fresh." t "." sfx) (str t "." sfx) fresh)))))

(def ^:private generated #(str/replace % "T10Reference." "T10Generated."))
(def ^:private reference #(str/replace % "T10Generated." "T10Reference."))

(defn- auxiliaries [ref]
  (filter #(and (str/starts-with? (str (:name %)) (str ref ".")) (#{:def :thm} (:kind %)))
          (env/all-constants @oracle)))

(defn- check-generated-block [out t]
  (let [ref (str "T10Reference." t)
        actual (lookup out (str "T10Generated." t ".rec"))
        expected (lookup @oracle (str ref ".rec"))
        levels (zipmap (:level-params actual) (map lvl/param (:level-params expected)))]
    (is (seq (auxiliaries ref)) ref)
    (is (tc/is-def-eq (tc/mk-tc-state @oracle)
                      (s/rename-expr (e/instantiate-level-params (:type actual) levels) reference)
                      (:type expected))
        (str ref " recursor type"))
    (doseq [ci (auxiliaries ref)]
      (let [expected (str (:name ci))]
        (compare-decl out (generated expected) expected reference)))))

(deftest frontend-generates-all-applicable-constructions
  ;; Ansatz's user-specs, as the oracle has them: every exported auxiliary,
  ;; constructor helpers and nested auxiliaries included
  (doseq [t ["Empty" "Unit" "Enum" "Rec" "Vec" "Spin" "Branch" "Inf" "Rose" "Assoc" "Disj"]]
    (testing t
      (check-generated-block (s/copy-inductive @oracle @oracle (str "T10Reference." t) generated) t))))

(deftest frontend-mutual-block-generates-lean-constructions
  ;; Lean `mutual inductive Tree … inductive Forest … end`: one declaration, every type's
  ;; auxiliaries compared with Lean's export of the same block
  (let [out (s/copy-inductive @oracle @oracle "T10Reference.Tree" generated)]
    (is (= ["T10Generated.Tree" "T10Generated.Forest"] (mapv str (:all (lookup out "T10Generated.Forest")))))
    (doseq [t ["Tree" "Forest"]]
      (check-generated-block out t))))

(defn- proof-env
  "env with Lean's bundled Init metadata (the instance registry the elaborator reads), as a
  proof session has it."
  [env]
  (attrs/with-bundled-metadata env))

(deftest functional-recursive-fields-compute-in-kernel
  ;; Ansatz's spin-bind / spin-run, written as kernel terms over the generated Spin
  (let [out (s/copy-inductive @oracle @oracle "T10Reference.Spin" generated)
        sp (fn [x & args] (apply ap (c (str "T10Generated.Spin." x)) args))
        spin (c "T10Generated.Spin")
        add (fn [a b] (ap (c "Nat.add") a b))
        ;; spin-bind s f := Spin.rec (fun _ => Spin) f (fun id k ih => await id (fun x => ih x)) (fun v k ih => yield v ih) s
        bind (fun [s spin f (s/arrow nat spin)]
                  (ap (c "T10Generated.Spin.rec" l1) (fun [_ spin] spin) f
                      (fun [id nat k (s/arrow nat spin) ih (s/arrow nat spin)]
                           (sp "await" id (fun [x nat] (e/app ih x))))
                      (fun [v nat k spin ih spin] (sp "yield" v ih))
                      s))
        ;; spin-run fuel s := Nat.rec (fun _ => Spin → Nat) (fun _ => 0) (fun n ih s => Spin.casesOn s ...) fuel s
        run (fun [fuel nat s spin]
                 (ap (c "Nat.rec" l1) (fun [_ nat] (s/arrow spin nat)) (fun [_ spin] (e/lit-nat 0))
                     (fun [m nat ih (s/arrow spin nat)]
                          (fun [s spin]
                               (ap (c "T10Generated.Spin.casesOn" l1) (fun [_ spin] nat) s
                                   (fun [v nat] v)
                                   (fun [id nat k (s/arrow nat spin)] (e/app ih (e/app k id)))
                                   (fun [v nat k spin] (e/app ih k)))))
                     fuel s))
        defn* (fn [env nm ty v] (env/check-constant env (env/mk-def (n nm) [] ty v :hints {:regular 1})))
        out (-> out
                (defn* "spinBind" (pi [s spin f (s/arrow nat spin)] spin) bind)
                (defn* "spinRun" (pi [fuel nat s spin] nat) run))]
    (doseq [suffix ["casesOn" "recOn" "below" "brecOn" "noConfusion"]]
      (is (some? (lookup out (str "T10Generated.Spin." suffix))) suffix))
    (testing "spin-bind-pure: bind (pure v) f = f v by rfl"
      (is (some? (lookup (a/prove-theorem 'spin-bind-pure '[v :- Nat, f :- (=> Nat T10Generated.Spin)]
                                          '(= T10Generated.Spin (spinBind (T10Generated.Spin.pure v) f) (f v))
                                          '[(rfl)] {:env (proof-env out)})
                         "spin-bind-pure"))))
    (testing "spin-program-kernel: run 4 (...) = n + 2 by rfl"
      (is (some? (lookup (a/prove-theorem 'spin-program-kernel '[m :- Nat]
                                          '(= Nat (spinRun 4 (spinBind (T10Generated.Spin.await m (fn [y :- Nat] (T10Generated.Spin.yield 9 (T10Generated.Spin.pure y))))
                                                                       (fn [y :- Nat] (T10Generated.Spin.pure (+ y 2)))))
                                                  (+ m 2))
                                          '[(rfl)] {:env (proof-env out)})
                         "spin-program-kernel"))))
    (testing "fuel exhausted and sufficient"
      (let [st (tc/mk-tc-state out)
            fuel-program (fn [k] (ap (c "spinRun") (e/lit-nat k)
                                     (sp "await" (e/lit-nat 3)
                                         (fun [y nat] (sp "yield" (e/lit-nat 9) (sp "pure" (add y (e/lit-nat 2))))))))]
        (is (= [0 0 0 5 5]
               (mapv (fn [k] (first (filter #(tc/is-def-eq st (fuel-program k) (e/lit-nat %)) [0 5])))
                     (range 5))))))))

;; --- enum noConfusion against both preludes ------------------------------------------------

(defn- with-lean-4-36-enum-helpers
  "env with Lean v4.36.0's Init/Core.lean noConfusionTypeEnum / noConfusionEnum (two universe
  levels, tag f : α → Nat, no codomain or DecidableEq dictionary), which the Init export lacks."
  [env]
  (let [ctx (u/context env)
        un (n "u") wn (n "w")
        U (lvl/param un) W (lvl/param wn)
        bool (c "Bool") ff (c "Bool.false") tt (c "Bool.true")
        a (u/local-decl ctx "α" (e/sort' U) :implicit)
        f (u/local-decl ctx "f" (u/mk-arrow ctx a nat))
        p (u/local-decl ctx "P" (e/sort' W))
        x (u/local-decl ctx "x" a) y (u/local-decl ctx "y" a)
        beq (u/app (c "Nat.beq") [(e/app f x) (e/app f y)])
        cases (fn [motive t fls tru]
                (u/app (u/const' "Bool.casesOn" [(u/get-level ctx (e/app motive tt))]) [motive t fls tru]))
        sort-w (e/lam (n "b") bool (e/sort' W) :default)
        ;; ((f x).beq (f y)).casesOn P (P → P)
        env (u/add-definition env ctx "noConfusionTypeEnum" [un wn] [a f p x y] (e/sort' W)
                              (cases sort-w beq p (u/mk-arrow ctx p p)))
        _ (u/set-env! ctx env)
        _ (u/implicit! ctx [p x y])
        h (u/local-decl ctx "h" (u/mk-eq ctx x y))
        b (u/local-decl ctx "b" bool)
        motive (u/mk-lambda-fvars ctx [b] (u/mk-arrow ctx (u/mk-eq ctx beq b)
                                                      (cases sort-w b p (u/mk-arrow ctx p p))))
        h1 (u/local-decl ctx "h'" (u/mk-eq ctx beq ff))
        fls (u/mk-lambda-fvars
             ctx [h1]
             (u/app (u/const' "False.elim" [W])
                    [(cases sort-w ff p (u/mk-arrow ctx p p))
                     (u/app (c "Nat.ne_of_beq_eq_false")
                            [(e/app f x) (e/app f y) h1
                             (u/app (u/const' "congrArg" [U l1]) [a nat x y f h])])]))
        h2 (u/local-decl ctx "h'" (u/mk-eq ctx beq tt))
        q (u/local-decl ctx "a" p)]
    (u/add-definition env ctx "noConfusionEnum" [un wn] [a f p x y h]
                      (u/app (u/const' "noConfusionTypeEnum" [U W]) [a f p x y])
                      (e/app (cases motive beq fls (u/mk-lambda-fvars ctx [h2 q] q))
                             (u/mk-eq-refl ctx beq)))))

(defn- enum
  "inductive t : Type with nullary constructors, and its constructions."
  [base t ctors]
  (s/define-inductive base [] 0 [[t type0 (mapv (fn [k] [(str t "." k) (c t)]) ctors)]]))

(defn- sort-poly-enum
  "inductive t : Sort u with nullary constructors, admitted through the kernel's add_inductive
  as Lean 4.36 does: with two or more constructors it eliminates only into Prop, with one into
  any Sort.  Then the frontend's construction sequence."
  [base t ctors]
  (let [un (n "u") T (e/const' (n t) [(lvl/param un)])
        env (env/add-inductive base (env/mk-inductive-decl [un] 0 false
                                                           [[t (e/sort' (lvl/param un)) (mapv (fn [k] [(str t "." k) T]) ctors)]]))
        env (cases/mk-cases-on env t)
        env (rec/mk-rec-on env t)
        env (ctor-idx/mk-ctor-idx env t)]
    (nc/mk-no-confusion env t)))

(defn- enum-no-confusion-body
  "The helper application under T.noConfusion's four binders {P} {x y} h."
  [env t]
  (-> (:value (lookup env (str t ".noConfusion"))) e/lam-body e/lam-body e/lam-body e/lam-body))

(deftest enum-no-confusion-follows-the-helper-telescope
  (let [color ["red" "green" "blue"]
        base (delay (with-lean-4-36-enum-helpers @test-env/env))]
    (testing "Lean 4.36 prelude: two levels, noConfusionEnum T T.ctorIdx P x y h"
      (let [out (enum @base "T36.Color" color)
            [hd args] (e/get-app-fn-args (enum-no-confusion-body out "T36.Color"))
            v (lvl/param (first (:level-params (lookup out "T36.Color.noConfusion"))))
            st (tc/mk-tc-state out)
            col #(c (str "T36.Color." %))
            nct (fn [p x y] (ap (e/const' (n "T36.Color.noConfusionType") [lvl/zero]) p (col x) (col y)))
            p (c "True")]
        (is (= "noConfusionEnum" (str (e/const-name hd))))
        (is (= [l1 v] (vec (e/const-levels hd))))
        (is (= 6 (count args)) "α f P x y h: no codomain or dictionary")
        (is (= "T36.Color.ctorIdx" (str (e/const-name (nth args 1)))))
        (let [nct-ci (lookup out "T36.Color.noConfusionType")
              [th targs] (e/get-app-fn-args (-> (:value nct-ci) e/lam-body e/lam-body e/lam-body))]
          (is (= "noConfusionTypeEnum" (str (e/const-name th))))
          (is (= [l1 (lvl/param (first (:level-params nct-ci)))] (vec (e/const-levels th))))
          (is (= ["T36.Color" "T36.Color.ctorIdx"] (mapv #(str (e/const-name %)) (subvec (vec targs) 0 2))))
          (is (= [(e/bvar 2) (e/bvar 1) (e/bvar 0)] (subvec (vec targs) 2)) "P x y")
          (is (= [:default :default :default] (s/binder-infos (:type nct-ci))))
          (is (= [:implicit :implicit :implicit :default]
                 (s/binder-infos (:type (lookup out "T36.Color.noConfusion"))))))
        (is (tc/is-def-eq st (nct p "red" "blue") p) "distinct constructors: P")
        (is (tc/is-def-eq st (nct p "green" "green") (e/arrow p p)) "equal constructors: P → P")
        ;; red ≠ green := fun h => Color.noConfusion h
        (let [eq (ap (c "Eq" l1) (c "T36.Color") (col "red") (col "green"))
              fls (c "False")]
          (is (env/verifies? out (e/arrow eq fls)
                             (e/lam (n "h") eq
                                    (ap (e/const' (n "T36.Color.noConfusion") [lvl/zero]) fls (col "red") (col "green") (e/bvar 0))
                                    :default))))
        (testing "one constructor: P → P and the identity"
          (let [body (enum-no-confusion-body (enum @base "T36.Solo" ["only"]) "T36.Solo")]
            (is (and (e/lam? body) (= (e/bvar 0) (e/lam-body body))))))))
    (testing "sort-polymorphic enums (Lean tests/elab/issue14904.lean)"
      (let [b2 (sort-poly-enum @base "T36.Bool2" ["true" "false"])
            u2 (sort-poly-enum @base "T36.Unit2" ["unit"])]
        (doseq [sfx ["ctorIdx" "noConfusionType" "noConfusion"]]
          (is (nil? (lookup b2 (str "T36.Bool2." sfx))) (str "Bool2 eliminates only into Prop: no " sfx))
          (is (some? (lookup u2 (str "T36.Unit2." sfx))) (str "Unit2." sfx)))
        (is (= (e/bvar 0) (e/lam-body (enum-no-confusion-body u2 "T36.Unit2"))))))
    (testing "Lean 4.33.1 prelude: three levels, codomain Nat and instDecidableEqNat"
      (let [out (enum @oracle "T33.Color" color)
            [hd args] (e/get-app-fn-args (enum-no-confusion-body out "T33.Color"))]
        (is (= "noConfusionEnum" (str (e/const-name hd))))
        (is (= 3 (count (e/const-levels hd))))
        (is (= ["Nat" "instDecidableEqNat" "T33.Color.ctorIdx"]
               (mapv #(str (e/const-name %)) (subvec (vec args) 1 4))))))))

;; --- Lean 4.36 mkCasesOnViaProjs? / mkRecOnViaCasesOn? -------------------------------------

(defn- prop-structure
  "structure t (params) : Prop with one constructor mk of the given fields."
  [base t params-type ctor-type]
  (s/define-inductive base [] 2 [[t params-type [[(str t ".mk") ctor-type]]]]))

(deftest prop-structure-cases-on-computes-on-opaque-proofs
  (let [pboth #(ap (c "PBoth") %1 %2)
        out (prop-structure @test-env/env "PBoth" (pi [p prop q prop] prop)
                            (pi [^:implicit p prop ^:implicit q prop left p right q] (pboth p q)))
        cases-ci (lookup out "PBoth.casesOn")
        [h args] (e/get-app-fn-args (s/strip-lams (:value cases-ci)))]
    (testing "casesOn applies the minor to the projections of the major"
      (is (e/bvar? h))
      (is (= [(e/proj (n "PBoth") 0 (e/bvar 1)) (e/proj (n "PBoth") 1 (e/bvar 1))] (vec args))))
    (testing "recOn is casesOn"
      (is (= (e/const' (n "PBoth.casesOn") (mapv lvl/param (:level-params cases-ci)))
             (:value (lookup out "PBoth.recOn")))))
    (testing "both compute on an opaque proof; the recursor permutation does not"
      (doseq [elim ["casesOn" "recOn"]]
        (is (env/verifies? out
                           (pi [p prop q prop h (pboth p q)]
                               (s/eq nat (ap (c (str "PBoth." elim) l1) p q (fun [_ (pboth p q)] nat) h
                                             (fun [a p b q] (e/lit-nat 7)))
                                     (e/lit-nat 7)))
                           (fun [p prop q prop h (pboth p q)] (ap (c "Eq.refl" l1) nat (e/lit-nat 7))))
            elim))
      (let [rec-app (fun [p prop q prop h (pboth p q)]
                         (ap (c "PBoth.rec" l1) p q (fun [_ (pboth p q)] nat) (fun [a p b q] (e/lit-nat 7)) h))
            st (tc/mk-tc-state out)]
        (is (some? (tc/infer-type st rec-app)))
        (is (not (tc/is-def-eq st rec-app (fun [p prop q prop h (pboth p q)] (e/lit-nat 7)))))))
    (testing "a dependent second proof field"
      (let [pdep #(ap (c "PDep") %1 %2)
            out (prop-structure out "PDep" (pi [p prop q (s/arrow p prop)] prop)
                                (pi [^:implicit p prop ^:implicit q (s/arrow p prop) hp p hq (e/app q hp)] (pdep p q)))]
        (is (env/verifies? out
                           (pi [p prop q (s/arrow p prop) h (pdep p q)]
                               (s/eq nat (ap (c "PDep.casesOn" l1) p q (fun [_ (pdep p q)] nat) h
                                             (fun [a p b (e/app q a)] (e/lit-nat 7)))
                                     (e/lit-nat 7)))
                           (fun [p prop q (s/arrow p prop) h (pdep p q)] (ap (c "Eq.refl" l1) nat (e/lit-nat 7)))))))
    (testing "an Exists-like proposition (Prop elimination only) keeps the recursor"
      (let [pex #(ap (c "PEx") %1 %2)
            out (prop-structure @test-env/env "PEx" (pi [α type0 p (s/arrow α prop)] prop)
                                (pi [^:implicit α type0 ^:implicit p (s/arrow α prop) w α h (e/app p w)] (pex α p)))]
        (is (= "PEx.rec" (str (e/const-name (e/get-app-fn (s/strip-lams (:value (lookup out "PEx.casesOn"))))))))))))

(defn- alias-prop-structure
  "AliasBoth (p q : Prop) : header with mk (hp : p) (hq : q), admitted by the kernel's
  add_inductive alone (no constructions), header a reducible alias chain ending in Prop."
  [env header]
  (let [both (fn [p q] (ap (c "AliasBoth") p q))]
    (env/add-inductive env (env/mk-inductive-decl
                            [] 2 false
                            [["AliasBoth" (pi [p prop q prop] (c header))
                              [["AliasBoth.mk" (pi [^:implicit p prop ^:implicit q prop hp p hq q] (both p q))]]]]))))

(defn- with-alias-chain
  "env with reducible PropAlias0 := Prop, PropAliasᵢ := PropAliasᵢ₋₁ up to k."
  [env k]
  (reduce (fn [env i]
            (env/check-constant env (env/mk-def (n (str "PropAlias" i)) [] type0
                                                (if (zero? i) prop (c (str "PropAlias" (dec i))))
                                                :hints :abbrev)))
          env (range (inc k))))

(deftest meta-cases-on-builder-uses-projections-where-lean-does
  ;; the meta-builder half of Ansatz's pure-cases-on-builder-uses-projections-where-lean-does
  (testing "a header that ends in a reducible alias for Prop is Prop-valued"
    (let [out (alias-prop-structure (with-alias-chain @test-env/env 0) "PropAlias0")
          meta-out (cases/mk-cases-on out "AliasBoth" "AliasBoth.casesOnMeta")
          meta-body (s/strip-lams (:value (lookup meta-out "AliasBoth.casesOnMeta")))
          rec-out (rec/mk-rec-on out "AliasBoth" "AliasBoth.recOnFallback")
          rec-body (s/strip-lams (:value (lookup rec-out "AliasBoth.recOnFallback")))]
      (is (e/proj? (e/app-arg meta-body)) "the minor applied to projections")
      (is (= "AliasBoth.rec" (str (e/const-name (e/get-app-fn rec-body)))) "recOn without casesOn: the recursor")))
  (testing "And: projections; Exists: the recursor"
    (let [out (cases/mk-cases-on @test-env/env "And" "And.casesOnMeta")
          ci (lookup out "And.casesOnMeta")]
      (is (e/proj? (e/app-arg (s/strip-lams (:value ci)))))
      (is (tc/is-def-eq (tc/mk-tc-state out) (:type ci) (:type (lookup out "And.casesOn")))))
    (let [out (cases/mk-cases-on @test-env/env "Exists" "Exists.casesOnMeta")]
      (is (= "Exists.rec" (str (e/const-name (e/get-app-fn (s/strip-lams (:value (lookup out "Exists.casesOnMeta")))))))))))
