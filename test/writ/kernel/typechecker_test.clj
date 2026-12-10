(ns writ.kernel.typechecker-test
  "Ported from Ansatz's test/ansatz/kernel/typechecker_test.clj,
  test/ansatz/kernel/edge_cases_test.clj,
  test/ansatz/kernel/reducibility_hints_test.clj and
  test/ansatz/kernel/expression_identity_test.clj (Apache 2.0): inference,
  definitional equality with Lean's structural equality underneath,
  reducibility hints in lazy delta, and the admission policy for unsafe
  and partial declarations, mutual blocks included."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.env :as env]
            [writ.kernel.export :as export]
            [writ.kernel.expr :as e]
            [writ.kernel.init-env :as init]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.reduce :as r]
            [writ.kernel.tc :as tc]))

(defn- nm [s] (n/from-string s))
(defn- c ([s] (e/const (nm s) [])) ([s lvls] (e/const (nm s) lvls)))
(defn- pi [x d body] (e/pi x d body :default))
(defn- lam [x d body] (e/lam x d body :default))
(defn- ap [f & xs] (e/mk-apps f xs))
(def ^:private b e/bvar)
(def ^:private l1 (l/succ l/zero))
(def ^:private prop e/prop)
(def ^:private type0 (e/sort l1))
(def ^:private type1 (e/sort (l/succ l1)))

(defn- refusal
  "The :kernel/error f throws, or nil when it returns."
  [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo ex (or (:kernel/error (ex-data ex)) :error))))

(defn- defn* [s type value & {:as more}]
  (merge {:kind :def :name (nm s) :level-params [] :type type :value value :hints 1 :safety :safe
          :all [(nm s)]}
         more))

(defn- axiom [s type & {:as more}] (merge {:kind :axiom :name (nm s) :level-params [] :type type} more))
(defn- thm [s type value] {:kind :thm :name (nm s) :level-params [] :type type :value value :all [(nm s)]})

(defn- tc0 [] (tc/mk-tc env/empty-env))

;; --- inference in the empty environment ---------------------------------------------------

(deftest inference
  (is (= type0 (tc/check (tc0) prop)) "Prop : Type")
  (is (= type1 (tc/check (tc0) type0)))
  (is (= (pi "x" prop prop) (tc/check (tc0) (lam "x" prop (b 0)))))
  (is (= type0 (tc/check (tc0) (ap (lam "x" type0 (b 0)) prop))))
  (let [t (tc0), s (tc/check t (pi "x" prop prop))]
    (is (e/sort? s))
    (is (tc/def-eq? t s type0) "imax 1 1 = 1"))
  (is (= type0 (tc/check (tc0) (e/let-expr "x" type0 prop (b 0)))))
  (testing "the inference cache ignores binder names and info, as Lean's expr_map"
    (let [t (tc0)]
      (is (= (tc/check t (pi "x" prop prop)) (tc/check t (e/pi "y" prop prop :implicit)))))))

(deftest definitional-equality
  (is (tc/def-eq? (tc0) prop prop))
  (is (tc/def-eq? (tc0) (ap (lam "x" type0 (b 0)) prop) prop) "beta")
  (is (tc/def-eq? (tc0) (e/let-expr "x" type0 prop (b 0)) prop) "zeta")
  (is (not (tc/def-eq? (tc0) prop type0)))
  (is (tc/def-eq? (tc0) (lam "x" prop (ap (lam "y" prop (b 0)) (b 0))) (lam "x" prop (b 0))))
  (testing "metadata payloads: structurally distinct, definitionally equal"
    (let [x (e/mdata [["source" "left"]] prop), y (e/mdata [["source" "right"]] prop)]
      (is (not (r/expr-eq? x y)))
      (is (tc/def-eq? (tc0) x y))))
  (testing "structural equality ignores binder names and binder info"
    (is (r/expr-eq? (pi "x" prop prop) (e/pi "y" prop prop :implicit))))
  (testing "projections of different structures are distinct"
    (is (not (r/expr-eq? (e/proj (nm "S1") 0 (e/fvar 1)) (e/proj (nm "S2") 0 (e/fvar 1)))))))

(deftest levels-and-universe-arguments
  (let [u (l/param (nm "u")), v (l/param (nm "v"))
        lhs (l/max (l/succ u) (l/succ v)), rhs (l/max (l/succ v) (l/succ u))]
    (testing "mk_max keeps the syntactic shape; equivalence is up to normal form"
      (is (not= lhs rhs))
      (is (l/equivalent? lhs rhs))
      (is (not= (l/succ (l/max u v)) rhs))
      (is (l/equivalent? (l/succ (l/max u v)) rhs)))
    (testing "constants with equivalent universes are equal by const_eq"
      (let [env (tc/add-decl env/empty-env {:kind :axiom :name (nm "C") :level-params [(nm "w")] :type (e/sort (l/param (nm "w")))})]
        (is (not (r/expr-eq? (c "C" [lhs]) (c "C" [rhs]))))
        (is (tc/def-eq? (tc/mk-tc env) (c "C" [lhs]) (c "C" [rhs])))))
    (testing "the same-definition shortcut is independent of syntactic universe arguments"
      (let [env (tc/add-decl env/empty-env (defn* "TraceD" (pi "P" prop prop) (lam "P" prop (b 0)) :level-params [(nm "w")]))]
        (is (tc/def-eq? (tc/mk-tc env) (ap (c "TraceD" [lhs]) prop) (ap (c "TraceD" [rhs]) prop)))))))

(deftest admission
  (testing "a well-typed axiom and definition"
    (is (some? (env/lookup (tc/add-decl env/empty-env (axiom "myAxiom" prop)) (nm "myAxiom"))))
    (is (some? (env/lookup (tc/add-decl env/empty-env (defn* "tracedId" (pi "x" prop prop) (lam "x" prop (b 0))))
                           (nm "tracedId")))))
  (testing "inductive records are refused by add-decl"
    (doseq [k [:induct :ctor :rec]]
      (is (= :not-supported (refusal #(tc/add-decl env/empty-env {:kind k :name (nm "TInd") :level-params [] :type prop}))))))
  (testing "universe parameters must be declared"
    (is (= :undefined-level-param (refusal #(tc/add-decl env/empty-env (axiom "badU" (e/sort (l/param (nm "u"))))))))
    (is (nil? (refusal #(tc/add-decl env/empty-env (axiom "goodU" (e/sort (l/param (nm "u"))) :level-params [(nm "u")]))))))
  (testing "a body that only type-checks without checking: Nat.succ True.intro"
    (is (= :app-type-mismatch
           (refusal #(tc/add-decl @init/env (defn* "bad" (c "Nat") (ap (c "Nat.succ") (c "True.intro")))))))))

(deftest a-lean-export-replays
  (let [ds (export/read-file "test/writ/kernel/fixtures/Nat.add_succ.ndjson")]
    (is (some? (env/lookup (reduce writ.kernel.inductive/add-item env/empty-env ds) (nm "Nat.add_succ"))))))

;; --- unsafe and partial ---------------------------------------------------------------------

(def ^:private P (c "P"))
(def ^:private base (delay (tc/add-decl env/empty-env (axiom "P" prop))))

(deftest unsafe-and-partial-admission-boundary
  (let [with-both (-> @base
                      (tc/add-decl (defn* "unsafeProof" P (c "unsafeProof") :safety :unsafe))
                      (tc/add-mutual [(defn* "partialProof" P (c "partialProof") :safety :partial)]))
        with-wrapper (tc/add-decl with-both (defn* "unsafeWrapper" P (c "unsafeProof") :safety :unsafe))]
    (testing "a self-referential unsafe definition is admitted on its own, a partial one as a block of one"
      (is (some? (env/lookup with-both (nm "unsafeProof"))))
      (is (some? (env/lookup with-both (nm "partialProof")))))
    (testing "a lone partial definition is checked as Lean's add_definition does: without itself, as safe"
      (is (= :unknown-constant (refusal #(tc/add-decl @base (defn* "selfPartial" P (c "selfPartial") :safety :partial)))))
      (is (= :partial-reference (refusal #(tc/add-decl with-both (defn* "lonePartial" P (c "partialProof") :safety :partial)))))
      (is (nil? (refusal #(tc/add-mutual with-both [(defn* "blockPartial" P (c "partialProof") :safety :partial)])))))
    (testing "nor directly nor through a wrapper does it prove a safe theorem or definition"
      (doseq [target ["unsafeProof" "unsafeWrapper"]]
        (is (= :unsafe-reference (refusal #(tc/add-decl with-wrapper (thm "safeTheorem" P (c target))))))
        (is (= :unsafe-reference (refusal #(tc/add-decl with-wrapper (defn* "safeWrapper" P (c target))))))))
    (testing "safe, partial and unsafe contexts follow Lean's separate policies"
      (doseq [[ctx target expected] [[:safe "unsafeProof" :unsafe-reference]
                                     [:partial "unsafeProof" :unsafe-reference]
                                     [:unsafe "unsafeProof" nil]
                                     [:safe "partialProof" :partial-reference]
                                     [:partial "partialProof" nil]
                                     [:unsafe "partialProof" nil]]]
        (is (= expected (refusal #(if (= :partial ctx)
                                    (tc/add-mutual with-both [(defn* "consumer" P (c target) :safety ctx)])
                                    (tc/add-decl with-both (defn* "consumer" P (c target) :safety ctx)))))
            (str ctx " using " target))))
    (testing "unsafe references in a safe declaration's header"
      (let [env (tc/add-decl @base (defn* "unsafeType" type0 prop :safety :unsafe))]
        (is (= :unsafe-reference (refusal #(tc/add-decl env (axiom "badHeader" (c "unsafeType"))))))))
    (testing "a safe definition cannot refer to itself"
      (is (= :unknown-constant (refusal #(tc/add-decl @base (defn* "k" P (c "k")))))))))

(deftest mutual-definitions
  (let [A (c "A")
        base (tc/add-decl env/empty-env (axiom "A" type0))
        d (fn [s v safety & kvs] (apply defn* s A v :safety safety :hints :opaque kvs))]
    (testing "a mutual partial group is admitted together"
      (let [env (tc/add-mutual base [(d "g" (c "h") :partial) (d "h" (c "g") :partial)])]
        (is (some? (env/lookup env (nm "g"))))
        (is (some? (env/lookup env (nm "h"))))))
    (is (= :invalid-declaration (refusal #(tc/add-mutual base [(d "k" (c "k") :safe)])))
        "safe definitions never take the mutual path")
    (is (= :invalid-declaration (refusal #(tc/add-mutual base [(d "g" (c "h") :partial) (d "h" (c "g") :unsafe)])))
        "mixed safety")
    (is (= :invalid-declaration (refusal #(tc/add-mutual base []))))
    (testing "a body of the wrong type"
      (let [env (-> base (tc/add-decl (axiom "B" type0)) (tc/add-decl (axiom "b" (c "B"))))]
        (is (= :value-type-mismatch (refusal #(tc/add-mutual env [(d "bad" (c "b") :partial)]))))))
    (testing "headers are checked before the block is added: one header naming another"
      (is (= :unknown-constant (refusal #(tc/add-mutual base [(d "f" (c "g") :unsafe :type (c "g"))
                                                              (d "g" (c "f") :unsafe :type (c "f"))])))))
    (is (= :universe-arity (refusal #(tc/add-mutual base [(d "f" (c "g") :unsafe :level-params [(nm "u")])
                                                          (d "g" (c "f") :unsafe :level-params [(nm "v")])])))
        "members referred to at the wrong universe arity")
    (is (= :app-type-mismatch (refusal #(tc/add-mutual base [(d "f" (c "g") :unsafe)
                                                             (d "g" (ap (lam "ignored" A (c "f")) type0) :unsafe)]))))
    (is (= :already-declared (refusal #(tc/add-mutual base [(d "f" (c "f") :unsafe) (d "f" (c "f") :unsafe)]))))
    (testing "a safe proof cannot use an admitted mutual block"
      (let [env (tc/add-mutual (tc/add-decl base (axiom "Q" prop))
                               [(defn* "l" (c "Q") (c "r") :safety :partial) (defn* "r" (c "Q") (c "l") :safety :partial)])]
        (is (= :partial-reference (refusal #(tc/add-decl env (thm "bad" (c "Q") (c "l"))))))))))

;; --- reducibility hints --------------------------------------------------------------------

(deftest lazy-delta-orders-hints-as-lean
  ;; abbrev first, then decreasing regular heights, opaque last
  (let [cmp #'tc/compare-hints]
    (doseq [[x y expected] [[-2 0 -1] [0 -2 1] [0 1 1] [4294967295 0 -1] [4294967295 2147483648 -1] [0 0 0] [-1 0 1]]]
      (is (= expected (cmp x y)) (str x " vs " y))))
  (testing "full unsigned heights"
    (let [env (-> env/empty-env
                  (tc/add-decl (defn* "a" type0 prop :hints 0))
                  (tc/add-decl (defn* "b" type0 prop :hints 4294967295)))]
      (is (tc/def-eq? (tc/mk-tc env) (c "a") (c "b")))
      (is (tc/def-eq? (tc/mk-tc env) (c "a") prop)))))

;; --- expression identity -------------------------------------------------------------------

(deftest independent-nodes-compare-structurally
  (let [sort-from (fn [lvl] (:type (first (export/read-declarations
                                           (java.io.StringReader.
                                            (str "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"
                                                 "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n"
                                                 (when (= 1 lvl) "{\"il\":1,\"succ\":0}\n")
                                                 "{\"ie\":0,\"sort\":" lvl "}\n"
                                                 "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n"))))))
        s0 (sort-from 0), s0' (sort-from 0), s1 (sort-from 1)
        admit (fn [declared expected]
                (refusal #(tc/add-decl (tc/add-decl env/empty-env (axiom "a" declared))
                                       (defn* "result" expected (c "a") :hints :opaque))))]
    (testing "Sort 0 and Sort 1 read from two exports at the same id"
      (is (not (tc/def-eq? (tc0) s0 s1)))
      (is (= :value-type-mismatch (admit s0 s1)))
      (is (not (tc/def-eq? (tc0) (pi "x" s0 (b 0)) (pi "x" s1 (b 0)))))
      (is (not (tc/def-eq? (tc0) (lam "x" s0 (b 0)) (lam "x" s1 (b 0))))))
    (testing "equal nodes from two exports"
      (is (not (identical? s0 s0')))
      (is (tc/def-eq? (tc0) s0 s0'))
      (is (nil? (admit s0 s0'))))))

(deftest hash-collisions-do-not-share-cache-entries
  ;; "Aa" and "BB" have equal string hashes, so equal Expr hashes
  (let [x (e/str-lit "Aa"), y (e/str-lit "BB")
        t (tc/mk-tc @init/env)]
    (is (= (e/hash-of x) (e/hash-of y)))
    (is (not (r/expr-eq? x y)))
    (is (= (c "String") (tc/check t x)))
    (is (tc/def-eq? t x x))
    (is (not (tc/def-eq? t x y)))
    (is (not (tc/def-eq? t y x)))
    (is (tc/def-eq? t y y))))

;; --- edge cases over Init -------------------------------------------------------------------

(deftest edge-cases-over-init
  (let [E @init/env, t (tc/mk-tc E), nat (c "Nat")]
    (is (tc/def-eq? t (c "True.intro") (c "True.intro")))
    (let [refl (ap (c "Eq.refl" [l1]) nat (e/nat-lit 0))]
      (is (tc/def-eq? t refl refl)))
    (testing "two different proofs of one proposition (proof irrelevance)"
      (let [p (tc/add-local! t (tc/fresh-fvar-id! t) "p" (c "True"))]
        (is (tc/def-eq? t p (c "True.intro")))))
    (is (tc/def-eq? t (tc/check t (e/nat-lit 42)) nat))
    (let [ty (tc/check t (lam "x" nat (b 0)))]
      (is (e/pi? ty))
      (is (tc/def-eq? t (e/binder-type ty) nat)))
    (is (tc/def-eq? t (tc/check t (ap (c "Nat.succ") (e/nat-lit 0))) nat))
    (is (some? (tc/check t (c "Nat.add"))))
    (is (e/sort? (tc/check t prop)))
    (is (e/sort? (tc/check t type0)))))
