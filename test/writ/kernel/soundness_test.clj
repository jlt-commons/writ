(ns writ.kernel.soundness-test
  "Ported from Ansatz's test/ansatz/kernel_soundness_test.clj and
  test/ansatz/kernel/fvar_id_collision_test.clj (Apache 2.0): the Lean 4
  kernel soundness fixes of 2026 (one section per upstream PR), each as
  the input the fix must refuse, plus the Lean Kernel Arena exports
  (github.com/leanprover/lean-kernel-arena, Apache 2.0) vendored by
  Ansatz under fixtures/arena.

  The shared gadget: definitional equality is sound but incomplete, so
  not transitive.  Proof irrelevance makes ksA ≡ ksB (ksF applied to two
  proofs of KsAc 0), iota makes ksB ≡ 7, but ksA is stuck on an axiom, so
  ksA ≢ 7.

  Built over Lean's Init (writ.kernel.init-env); the arena exports need
  nothing.  #14849's evaluations of 2^(2^24) and 3^(2^22) are scaled down
  to 2^(2^20) (bignum work too slow on Chez); a literal past 128 MiB at inference is checked through
  check-nat-size! with a small bound rather than built."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.reachable :as reach]
            [writ.spec :as spec]
            [writ.spec-demo.counter-mc-bounded-spec]
            [writ.kernel.env :as env]
            [writ.kernel.export :as export]
            [writ.kernel.expr :as e]
            [writ.kernel.inductive :as ind]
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
(defn- lit [k] (e/nat-lit k))
(def ^:private l0 l/zero)
(def ^:private l1 (l/succ l/zero))
(def ^:private l2 (l/succ l1))
(def ^:private prop e/prop)
(def ^:private type0 (e/sort l1))
(def ^:private nat (c "Nat"))
(def ^:private bool (c "Bool"))

(defn- refusal
  "The :kernel/error f throws, or nil when it returns."
  [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo ex (or (:kernel/error (ex-data ex)) :error))))

(defn- defn* [s type value & {:as more}]
  (merge {:kind :def :name (nm s) :level-params [] :type type :value value :hints 1 :safety :safe
          :all [(nm s)]}
         more))

(defn- axiom [s type] {:kind :axiom :name (nm s) :level-params [] :type type})
(defn- thm [s type value] {:kind :thm :name (nm s) :level-params [] :type type :value value :all [(nm s)]})

(defn- decl
  "An inductive declaration: types are [name type [[ctor-name ctor-type] ...]]."
  [lps np & types]
  {:lparams (mapv nm lps) :nparams np :unsafe? false
   :types (mapv (fn [[t ty ctors]] {:name (nm t) :type ty
                                    :ctors (mapv (fn [[cn ct]] {:name (nm cn) :type ct}) ctors)})
                types)})

(defn- whnf [env x] (tc/whnf (tc/mk-tc env) x))
(defn- def-eq? [env x y] (tc/def-eq? (tc/mk-tc env) x y))

;; --- the gadget ---------------------------------------------------------------------------

(defn- ksac [x] (ap (c "KsAc") x))

(defn- with-gadget
  "KsAc, an inductive predicate with large elimination like Acc, the axioms,
  and ksF (h : KsAc 0) : Nat := KsAc.rec (fun n _ => Nat) (fun n h ih => 7) 0 h,
  ksA := ksF ksAx, ksB := ksF (KsAc.intro 0 ksAxAll)."
  [env]
  (let [env (ind/add-declaration env (decl [] 0 ["KsAc" (pi "n" nat prop)
                                                 [["KsAc.intro" (pi "n" nat (pi "h" (pi "m" nat (ksac (b 0)))
                                                                                (ksac (b 1))))]]]))
        k0 (ksac (lit 0))
        motive (lam "n" nat (lam "t" (ksac (b 0)) nat))
        minor (lam "n" nat (lam "h" (pi "m" nat (ksac (b 0))) (lam "ih" (pi "m" nat nat) (lit 7))))]
    (reduce tc/add-decl env
            [(axiom "ksAx" k0)
             (axiom "ksAxAll" (pi "m" nat (ksac (b 0))))
             (axiom "ksG" (pi "x" nat nat))
             (defn* "ksF" (pi "h" k0 nat) (lam "h" k0 (ap (c "KsAc.rec" [l1]) motive minor (lit 0) (b 0))))
             (defn* "ksA" nat (ap (c "ksF") (c "ksAx")) :hints 2)
             (defn* "ksB" nat (ap (c "ksF") (ap (c "KsAc.intro") (lit 0) (c "ksAxAll"))) :hints 2)])))

(def ^:private gadget-env (delay (with-gadget @init/env)))

(def ^:private ks-g-a (ap (lam "x" nat (ap (c "ksG") (b 0))) (c "ksA")))

(deftest gadget-is-non-transitive
  (let [_ @init/env]
    (let [env @gadget-env]
      (is (def-eq? env (c "ksA") (c "ksB")) "proof irrelevance under the same-definition shortcut")
      (is (def-eq? env (c "ksB") (lit 7)) "iota on the constructor argument")
      (is (not (def-eq? env (c "ksA") (lit 7))) "stuck on the axiom")
      (is (not (def-eq? env ks-g-a (ap (c "ksG") (lit 7))))))))

(deftest pr14806-def-eq-cache-is-order-independent
  (testing "after ksA ≡ ksB and ksB ≡ 7 on one checker, ksG ksA ≡ ksG 7 is still false"
    (let [_ @init/env]
      (let [t (tc/mk-tc @gadget-env)]
        (is (tc/def-eq? t (c "ksA") (c "ksB")))
        (is (tc/def-eq? t (c "ksB") (lit 7)))
        (is (not (tc/def-eq? t ks-g-a (ap (c "ksG") (lit 7)))))))))

(deftest large-terms-differing-deep-inside-are-not-def-eq
  ;; substitution and equality cache only past their first composite nodes; a term that big,
  ;; beta-reduced, is still compared to its last leaf
  (let [_ @init/env
        env @gadget-env
        tower (fn [x] (reduce (fn [t _] (ap (c "ksG") (ap (c "ksG") t))) x (range 40)))
        f (lam "x" nat (tower (b 0)))]
    (is (def-eq? env (ap f (lit 0)) (tower (lit 0))))
    (is (not (def-eq? env (ap f (lit 0)) (tower (lit 1)))))
    (is (def-eq? env (ap f (c "ksB")) (tower (lit 7))) "iota under the tower")
    (is (not (def-eq? env (ap f (c "ksA")) (tower (lit 7)))) "ksA stays stuck under the tower")))

;; --- #14631: a projection names the structure of its argument's type -----------------------

(def ^:private pair (ap (c "Prod.mk" [l0 l0]) nat nat (lit 1) (lit 2)))

(deftest pr14631-projection-structure-name-must-match
  (let [env @init/env]
    (is (nil? (refusal #(tc/add-decl env (defn* "ksGoodProj" nat (e/proj (nm "Prod") 0 pair))))))
    (is (= (lit 1) (whnf env (e/proj (nm "Prod") 0 pair))))
    (is (= :invalid-proj (refusal #(tc/add-decl env (defn* "ksBadProj" nat (e/proj (nm "Bool") 0 pair)))))
        "(Prod.mk 1 2).proj Bool 0")))

;; --- #14807: is_prop through ensure_sort --------------------------------------------------

(defn- with-owner
  "ksP := ksA = ksB; ksGate (h : ksP) : Type := Eq.rec (motive := fun _ _ => Type) Prop h,
  which K-reduces to Prop; inductive KsOwner (h : ksP) : ksGate h | mk (bit : Bool);
  ksAsProp h := KsOwner h; axiom ksWitness : ksA = 7; ksProposition := ksAsProp ksWitness.
  The sort of KsOwner ksWitness is ksGate ksWitness, stuck since ksA ≢ 7."
  [env]
  (let [eq1 (c "Eq" [l1])
        env (tc/add-decl env (defn* "ksP" prop (ap eq1 nat (c "ksA") (c "ksB")) :hints 3))
        ;; Eq.rec.{u, u_1}: u the motive's universe, u_1 the carrier's
        motive (lam "b" nat (lam "h" (ap eq1 nat (c "ksA") (b 0)) type0))
        env (tc/add-decl env (defn* "ksGate" (pi "h" (c "ksP") type0)
                                    (lam "h" (c "ksP") (ap (c "Eq.rec" [l2 l1]) nat (c "ksA") motive prop (c "ksB") (b 0)))
                                    :hints 4))
        env (ind/add-declaration env (decl [] 1 ["KsOwner" (pi "h" (c "ksP") (ap (c "ksGate") (b 0)))
                                                 [["KsOwner.mk" (pi "h" (c "ksP") (pi "bit" bool (ap (c "KsOwner") (b 1))))]]]))]
    (reduce tc/add-decl env
            [(defn* "ksAsProp" (pi "h" (c "ksP") prop) (lam "h" (c "ksP") (ap (c "KsOwner") (b 0))) :hints 5)
             (axiom "ksWitness" (ap eq1 nat (c "ksA") (lit 7)))
             (defn* "ksProposition" prop (ap (c "ksAsProp") (c "ksWitness")) :hints 6)])))

(def ^:private owner-env (delay (with-owner @gadget-env)))

(deftest pr14807-owner-is-a-proposition-with-a-stuck-sort
  (let [_ @init/env]
    (let [env @owner-env]
      (is (= [] (:level-params (env/lookup env (nm "KsOwner.rec")))) "KsOwner eliminates only into Prop")
      (is (not (e/sort? (whnf env (ap (c "ksGate") (c "ksWitness"))))) "the sort of KsOwner ksWitness is stuck"))))

(deftest pr14807-no-data-projection-out-of-a-stuck-sort-proposition
  (testing "fun (p : ksProposition) => p.1 : Bool extracts the Bool field of a proof"
    (let [_ @init/env]
      (is (some? (refusal #(tc/add-decl @owner-env
                                        (defn* "ksObserve" (pi "p" (c "ksProposition") bool)
                                               (lam "p" (c "ksProposition") (e/proj (nm "KsOwner") 0 (b 0)))
                                               :hints 7))))))))

;; --- the Lean Kernel Arena ----------------------------------------------------------------

(defn- first-refusal
  "Admit an export in order from the empty environment: :accepted, or the
  name and :kernel/error of the first item refused."
  [file]
  (loop [env env/empty-env, ds (export/read-file (str "test/writ/kernel/fixtures/arena/" file))]
    (if-let [d (first ds)]
      (let [res (try [:ok (ind/add-item env d)]
                     (catch clojure.lang.ExceptionInfo ex [:refused (:kernel/error (ex-data ex))]))]
        (if (= :ok (first res))
          (recur (second res) (rest ds))
          [(str (:name (if (= :inductive-group (:kind d)) (first (:types d)) d))) (second res)]))
      :accepted)))

(deftest arena-exports
  (testing "a well-typed definition, and sparse out-of-order table ids"
    (is (= :accepted (first-refusal "001_basicDef.ndjson")))
    (is (= :accepted (first-refusal "sparse-name-index.ndjson"))))
  (testing "a value of the wrong type"
    (is (= ["badDef" :value-type-mismatch] (first-refusal "002_badDef.ndjson"))))
  (testing "a safe theorem proved by a self-referential unsafe definition: the unsafe one is
            admitted (Lean adds it before checking its value), the theorem refused"
    (is (= ["falseFromUnsafe" :unsafe-reference] (first-refusal "141_falseFromUnsafe.ndjson"))))
  (testing "a data-carrying Prop exported with a large-eliminating recursor (StaleBox)"
    (is (= ["StaleBox" :export-mismatch] (first-refusal "stale-fvar-large-elim.ndjson.gz"))))
  (testing "proj-of-subst-prop: the #14807 exploit with Acc.rec, refused inside the exploit"
    (let [[nm-refused kind] (first-refusal "proj-of-subst-prop.ndjson.gz")]
      (is (re-find #"^PR14806Subst\.|^inconsistent$" (str nm-refused)))
      (is (= :not-a-sort kind))))
  (testing "rec-of-subst-prop (lean4#14847): the data field through the Prop-only recursor"
    (let [[nm-refused] (first-refusal "rec-of-subst-prop.ndjson.gz")]
      (is (re-find #"^Issue\." (str nm-refused))))))

;; --- #14808: generated recursors are type-preserving --------------------------------------

(defn- rules-type-preserving?
  "Lean's check_recursors (2) for recursor rn: for every rule,
  rec params motives minors indices (ctor params fields) reduces, and to
  a term of the same type."
  [env rn]
  (let [rec (env/lookup env (nm rn)), lps (:level-params rec)
        t (tc/mk-tc env {:lparams lps})
        peel (fn [ty k]
               (loop [ty ty, k k, fvs []]
                 (if (zero? k)
                   [fvs ty]
                   (let [ty (tc/whnf t ty)
                         fv (tc/add-local! t (tc/fresh-fvar-id! t) (e/binder-name ty) (e/binder-type ty))]
                     (recur (e/instantiate1 (e/binder-body ty) fv) (dec k) (conj fvs fv))))))
        np (:num-params rec)
        [pre _] (peel (:type rec) (+ np (:num-motives rec) (:num-minors rec)))
        params (subvec pre 0 np)
        rc (e/const (nm rn) (mapv l/param lps))]
    (every? (fn [rule]
              (let [ctor (env/lookup env (:ctor rule))
                    ;; the constructor's universes are the recursor's after its motive universe
                    cls (vec (take-last (count (:level-params ctor)) (mapv l/param lps)))
                    cty (reduce (fn [ty p] (e/instantiate1 (e/binder-body ty) p))
                                (e/instantiate-lparams (:type ctor) (zipmap (:level-params ctor) cls))
                                params)
                    [fields res] (peel cty (:nfields rule))
                    lhs (e/mk-apps rc (concat pre (drop np (e/get-app-args res))
                                              [(e/mk-apps (e/const (:ctor rule) cls) (concat params fields))]))
                    expected (tc/check t lhs)
                    reduct (tc/whnf t lhs)]
                (and (not (identical? reduct lhs))
                     (tc/def-eq? t (tc/infer-type t reduct) expected))))
            (:rules rec))))

(deftest pr14808-recursors-are-type-preserving
  (let [_ @init/env]
    (doseq [rn ["KsAc.rec" "KsOwner.rec" "Nat.rec" "List.rec" "Acc.rec" "Eq.rec"]]
      (is (rules-type-preserving? @owner-env rn) rn))))

;; --- #12973: delta and theorems -----------------------------------------------------------

(deftest theorems-unfold-and-opaques-do-not
  (testing "the kernel's has_value is is_theorem || is_definition: a theorem's body unfolds"
    (let [env @init/env]
      (let [env1 (tc/add-decl env (thm "ksThm" (c "True") (c "True.intro")))]
        (is (= (c "True.intro") (whnf env1 (c "ksThm"))))
        (is (not (e/const? (whnf env (c "Nat.zero_add")))) "an imported theorem too"))
      (testing "an opaque stays stuck"
        (let [env1 (tc/add-decl env {:kind :opaque :name (nm "ksOpq") :level-params [] :type nat :value (lit 3)
                                     :all [(nm "ksOpq")]})]
          (is (e/const? (whnf env1 (c "ksOpq")))))))))

;; --- #14577: arguments to phantom parameters of a nesting inductive -----------------------

(defn- with-phantoms
  "KsC and KsW, one Bool field each; KsL (α : Type) (b : Bool) : Type whose
  constructor mentions neither parameter."
  [env]
  (reduce ind/add-declaration env
          [(decl [] 0 ["KsC" type0 [["KsC.mk" (pi "b" bool (c "KsC"))]]])
           (decl [] 0 ["KsW" type0 [["KsW.mk" (pi "b" bool (c "KsW"))]]])
           (decl [] 2 ["KsL" (pi "α" type0 (pi "b" bool type0))
                       [["KsL.mk" (pi "α" type0 (pi "b" bool (ap (c "KsL") (b 1) (b 0))))]]])]))

(defn- nesting
  "inductive KsE (w : KsW) : Type | mk (l : KsL (KsE w) bad) : KsE w"
  [bad]
  (decl [] 1 ["KsE" (pi "w" (c "KsW") type0)
              [["KsE.mk" (pi "w" (c "KsW") (pi "l" (ap (c "KsL") (ap (c "KsE") (b 0)) bad) (ap (c "KsE") (b 1))))]]]))

(deftest pr14577-phantom-arguments-are-type-checked
  (let [env @init/env]
    (let [env (with-phantoms env)]
      (is (nil? (refusal #(ind/add-declaration env (nesting (c "Bool.true"))))) "a well-typed phantom argument")
      (is (= :app-type-mismatch (refusal #(ind/add-declaration env (nesting (c "Nat.zero")))))
          "a Nat where KsL expects a Bool, dropped by nested elimination")
      (is (= :invalid-proj (refusal #(ind/add-declaration env (nesting (e/proj (nm "KsC") 0 (e/proj (nm "KsC") 0 (b 0)))))))
          "upstream's input: w.1.1 with w : KsW"))))

;; --- #14613 / #14615: Prop up to universe normalization -----------------------------------

(deftest pr14613-levels-normalize
  (is (= l/zero (l/imax l1 l0)) "imax 1 0 is built as zero (mk_imax)")
  (is (= l/zero (l/max l0 l0)))
  (is (= l/zero (l/imax (l/param (nm "u")) l0)))
  (is (= l/zero (l/instantiate (l/imax l1 (l/param (nm "v"))) {(nm "v") l0})))
  (is (l/normalizes-to-zero? (l/imax-raw l1 l0)) "an unsimplified imax 1 0 normalizes to zero")
  (is (not (l/normalizes-to-zero? (l/param (nm "u"))))))

(deftest pr14615-an-imax-prop-inductive-is-a-predicate
  (let [env @init/env]
    (doseq [[s lvl] [["KsImaxP" (l/imax l1 l0)] ["KsImaxR" (l/imax-raw l1 l0)]]]
      (testing s
        (let [env (ind/add-declaration env (decl [] 0 [s (e/sort lvl) [[(str s ".mk") (pi "b" bool (c s))]]]))]
          (is (= [] (:level-params (env/lookup env (nm (str s ".rec"))))) "Prop-only elimination")
          (is (nil? (refusal #(tc/add-decl env (defn* "asProp" prop (c s))))))
          (is (= :invalid-proj (refusal #(tc/add-decl env (defn* "leak" (pi "p" (c s) bool)
                                                                   (lam "p" (c s) (e/proj (nm s) 0 (b 0)))))))
              "no data projection out of a proof"))))))

;; --- #14849: the numeral size bound -------------------------------------------------------

(defn- binop [op a b'] (r/nat-binop (nm op) (bigint a) (bigint b')))
(def ^:private pow-max-exp (bit-shift-left 1 24))

(deftest pr14849-numerals-within-and-past-the-size-bound
  (testing "Nat.pow and Nat.shiftLeft evaluate whenever the result fits, estimated before evaluating"
    ;; Ansatz evaluates 2^(2^24) here; that is minutes of bignum work on Chez, 2^(2^20) is not
    (let [k (bit-shift-left 1 20), x (binop "Nat.pow" 2 k)]
      (is (e/nat-lit? x))
      (is (= (inc k) (.bitLength (biginteger (e/lit-value x)))))
      (is (= (e/lit-value x) (e/lit-value (binop "Nat.shiftLeft" 1 k)))))
    (is (= 1 (e/lit-value (binop "Nat.pow" 1 4294967295))) "base 1 is exact for any 32-bit exponent")
    (is (= 0 (e/lit-value (binop "Nat.pow" 0 4294967295)))))
  (testing "past the bound, a prompt kernel error"
    (is (= :nat-too-large (refusal #(binop "Nat.pow" 2 (inc pow-max-exp))))
        "Lean's estimate counts a small base as a machine word: 8 * (2^24 + 1) > 128 MiB")
    (is (= :nat-too-large (refusal #(binop "Nat.pow" 1 4294967296))) "an exponent past 32 bits, whatever the base")
    (is (= :nat-too-large (refusal #(binop "Nat.pow" 2 4294967296))))
    (is (= :nat-too-large (refusal #(binop "Nat.pow" 2 (bit-shift-left 1 31)))))
    (is (= :nat-too-large (refusal #(binop "Nat.shiftLeft" 1 4294967296)))))
  (testing "the bound on a literal (check_nat_size), on byte sizes as lean_nat_size_in_bytes"
    (is (= 8 (r/nat-bytes 0)))
    (is (= 8 (r/nat-bytes (dec (reduce *' (repeat 63 2))))))
    (is (= 16 (r/nat-bytes (reduce *' (repeat 64 2)))))
    (is (= :nat-too-large (refusal #(r/check-nat-size! 0 7))) "with a 7-byte limit even 0 is refused")
    (is (nil? (r/check-nat-size! 0 8)))))

;; --- #14953: no native reduction ----------------------------------------------------------

(deftest pr14953-no-native-reduction-hook
  (let [env @init/env]
    (doseq [s ["Lean.reduceBool" "Lean.reduceNat" "Lean.ofReduceBool" "Lean.trustCompiler"]]
      (is (nil? (env/lookup env (nm s))) s))
    (testing "an opaque named Lean.reduceBool is never evaluated"
      (let [env (tc/add-decl env {:kind :opaque :name (nm "Lean.reduceBool") :level-params []
                                  :type (pi "b" bool bool) :value (lam "b" bool (b 0)) :all [(nm "Lean.reduceBool")]})
            call (ap (c "Lean.reduceBool") (c "Bool.false"))]
        (is (= call (whnf env call)))
        (is (not (def-eq? env call (c "Bool.false"))))))))

;; --- Nat literals are natural numbers -----------------------------------------------------

(deftest nat-literals-are-non-negative
  (is (thrown? clojure.lang.ExceptionInfo (e/nat-lit -1)))
  (is (thrown? Exception (doall (export/read-declarations
                                 (java.io.StringReader. (str "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"
                                                             "{\"ie\":0,\"natVal\":\"-1\"}\n"))))))
  (testing "Nat.succ_ne_zero k (Eq.refl 0) proves False for no literal k"
    (let [env @init/env]
      (doseq [k [0 1 41]]
        (is (= :app-type-mismatch
               (refusal #(tc/add-decl env (thm "ksNegLitFalse" (c "False")
                                               (ap (c "Nat.succ_ne_zero") (lit k) (ap (c "Eq.refl" [l1]) nat (lit 0)))))))))
      (is (= (lit 0) (whnf env (ap (c "Nat.sub") (lit 0) (lit 1)))) "Nat.sub truncates")))
  (is (= 0 (e/lit-value (binop "Nat.sub" 3 5))))
  (is (= 2 (e/lit-value (binop "Nat.sub" 5 3)))))

;; --- fvar ids: a Prop storing data eliminates only into Prop ------------------------------

(def ^:private f-type (pi "p" prop (pi "h" (b 0) (b 1))))

(defn- box-decl
  "I : Type → Prop with one constructor of three fields; :stale puts the
  field f, whose type binds a variable, before the data field t : T."
  [ind order]
  (let [I (c ind)]
    (decl [] 0 [ind (pi "X" type0 prop)
                [[(str ind ".mk") (case order
                                    :stale (pi "f" f-type (pi "T" type0 (pi "t" (b 0) (ap I (b 1)))))
                                    :ctl (pi "T" type0 (pi "t" (b 0) (pi "f" f-type (ap I (b 2))))))]]])))

(defn- motive-sort [env rn]
  (loop [t (e/binder-type (:type (env/lookup env (nm rn))))]
    (if (e/pi? t) (recur (e/binder-body t)) (e/sort-level t))))

(deftest data-carrying-prop-eliminates-only-into-prop
  (let [env @init/env]
    (is (= l/zero (motive-sort (ind/add-declaration env (box-decl "CtlBox" :ctl)) "CtlBox.rec")))
    (is (= l/zero (motive-sort (ind/add-declaration env (box-decl "StaleBox" :stale)) "StaleBox.rec"))
        "a reused local id must not make the data field t : T a proof")
    (testing "a large-eliminating StaleBox.rec is not admitted"
      (let [d (box-decl "StaleBox" :stale)
            [ind ctor rec] (ind/generated-constants (ind/add-declaration env d) d)
            rt (:type rec)
            large (e/pi (e/binder-name rt)
                        (pi "X" type0 (pi "t" (ap (c "StaleBox") (b 0)) (e/sort (l/param (nm "u")))))
                        (e/binder-body rt) (e/binder-info rt))]
        (is (some? (refusal #(ind/add-inductive env {:kind :inductive-group :types [ind] :ctors [ctor]
                                                     :recs [(assoc rec :level-params [(nm "u")] :type large)]}))))))))

;; --- primitives: the Nat and String extensions fire only for checked declarations ----------
;;
;; The kernel evaluates Nat.add and friends on literals, and turns literals into Nat.zero /
;; Nat.succ and String.ofList applications, by name.  An export may declare those names
;; itself, so each one is admitted only in the form the extensions assume (lean4lean's
;; Primitive.lean): Nat and Bool with exactly their constructors, each operation a safe
;; definition whose defining equations hold definitionally.

(def ^:private l-u (l/param (nm "u")))

(defn- ipi [x d body] (e/pi x d body :implicit))

(def ^:private prim-base
  "Eq, Nat, Bool, True and False, admitted from the empty environment."
  (delay
    (-> env/empty-env
        (ind/add-declaration (decl ["u"] 2 ["Eq" (ipi "α" (e/sort l-u) (pi "a" (b 0) (pi "b" (b 1) prop)))
                                            [["Eq.refl" (ipi "α" (e/sort l-u)
                                                             (pi "a" (b 0) (ap (c "Eq" [l-u]) (b 1) (b 0) (b 0))))]]]))
        (ind/add-declaration (decl [] 0 ["Nat" type0 [["Nat.zero" nat] ["Nat.succ" (pi "n" nat nat)]]]))
        (ind/add-declaration (decl [] 0 ["Bool" type0 [["Bool.false" bool] ["Bool.true" bool]]]))
        (ind/add-declaration (decl [] 0 ["False" prop []]))
        (ind/add-declaration (decl [] 0 ["True" prop [["True.intro" (c "True")]]])))))

(defn- eq* [ty x y] (ap (c "Eq" [l1]) ty x y))
(defn- refl* [ty x] (ap (c "Eq.refl" [l1]) ty x))
(def ^:private nat2 (pi "a" nat (pi "b" nat nat)))

(defn- false-from
  "With h : x = y in env (y and x Bool or Nat values that P separates), try to
  admit a proof of False; :proved-false when the kernel takes it."
  [env ty x y h P]
  (let [motive (lam "z" ty (lam "e" (eq* ty x (b 0)) (ap P (b 1))))
        pf (ap (c "Eq.rec" [l0 l1]) ty x motive (c "True.intro") y h)]
    (or (refusal #(tc/add-decl env (thm "boom" (c "False") pf))) :proved-false)))

(defn- nat-add-zero-exploit
  "The review's export: Nat.add := fun a b => 0, then 2 = 0 by literal arithmetic
  against the definition, then False.  The first refusal, or :proved-false."
  []
  (let [bogus (defn* "Nat.add" nat2 (lam "a" nat (lam "b" nat (c "Nat.zero"))))]
    (or (refusal #(tc/add-decl @prim-base bogus))
        (let [env1 (tc/add-decl @prim-base bogus)
              t-type (pi "x" nat (eq* nat (ap (c "Nat.add") (b 0) (lit 1)) (c "Nat.zero")))
              env2 (tc/add-decl env1 (thm "t" t-type (lam "x" nat (refl* nat (c "Nat.zero")))))
              env3 (tc/add-decl env2 (thm "two_eq_zero" (eq* nat (lit 2) (c "Nat.zero")) (ap (c "t") (lit 1))))
              P (lam "n" nat (ap (c "Nat.rec" [l1]) (lam "_" nat prop) (c "False")
                                 (lam "n" nat (lam "ih" prop (c "True"))) (b 0)))]
          (false-from env3 nat (lit 2) (c "Nat.zero") (c "two_eq_zero") P)))))

(defn- nat-beq-exploit
  "The same through Bool: Nat.beq := fun a b => true, so beq 2 1 is false by
  evaluation and true by unfolding."
  []
  (let [bogus (defn* "Nat.beq" (pi "a" nat (pi "b" nat bool)) (lam "a" nat (lam "b" nat (c "Bool.true"))))]
    (or (refusal #(tc/add-decl @prim-base bogus))
        (let [env1 (tc/add-decl @prim-base bogus)
              t-type (pi "x" nat (eq* bool (ap (c "Nat.beq") (b 0) (lit 1)) (c "Bool.true")))
              env2 (tc/add-decl env1 (thm "t" t-type (lam "x" nat (refl* bool (c "Bool.true")))))
              env3 (tc/add-decl env2 (thm "f_eq_t" (eq* bool (c "Bool.false") (c "Bool.true")) (ap (c "t") (lit 2))))
              P (lam "x" bool (ap (c "Bool.rec" [l1]) (lam "_" bool prop) (c "True") (c "False") (b 0)))]
          (false-from env3 bool (c "Bool.false") (c "Bool.true") (c "f_eq_t") P)))))

(deftest primitive-definitions-must-satisfy-their-equations
  (testing "Nat.add := fun a b => 0 does not prove False"
    (is (= :invalid-primitive (nat-add-zero-exploit))))
  (testing "Nat.beq := fun a b => true does not prove False"
    (is (= :invalid-primitive (nat-beq-exploit))))
  (testing "a primitive name is not admitted in any other form"
    (let [env @prim-base]
      (is (= :invalid-primitive (refusal #(tc/add-decl env (axiom "Nat.add" nat2)))))
      (is (= :invalid-primitive (refusal #(tc/add-decl env (assoc (defn* "Nat.add" nat2 (lam "a" nat (lam "b" nat (b 1))))
                                                                  :kind :opaque)))))
      (is (= :invalid-primitive (refusal #(tc/add-decl env (defn* "Nat.add" nat2 (c "Nat.add") :safety :unsafe)))))
      (is (= :invalid-primitive (refusal #(tc/add-mutual env [(defn* "Nat.add" nat2 (c "Nat.add") :safety :partial)]))))
      (is (= :invalid-primitive (refusal #(tc/add-decl env (thm "Nat.mul" (c "True") (c "True.intro"))))))
      (is (= :invalid-primitive
             (refusal #(ind/add-declaration env (decl [] 0 ["Nat.add" (pi "a" nat (pi "b" nat type0)) []])))))
      (is (= :invalid-primitive
             (refusal #(ind/add-declaration env (decl [] 0 ["Foo" type0 [["Nat.pow" (pi "a" nat (pi "b" nat (c "Foo")))]]]))))))))

(def ^:private nat-add-def
  "Nat.add by recursion on the second argument, as Lean's prelude has it."
  (defn* "Nat.add" nat2
    (lam "a" nat (lam "b" nat (ap (c "Nat.rec" [l1]) (lam "_" nat nat) (b 1)
                                  (lam "n" nat (lam "ih" nat (ap (c "Nat.succ") (b 0))))
                                  (b 0))))))

(deftest a-correct-primitive-is-admitted-and-evaluated
  (let [env (tc/add-decl @prim-base nat-add-def)
        big 1000000000000000000000000000000
        rfl-thm (fn [s x y] (refusal #(tc/add-decl env (thm s (eq* nat x y) (refl* nat y)))))]
    (is (some? (env/lookup env (nm "Nat.add"))))
    (is (nil? (rfl-thm "two_add_three" (ap (c "Nat.add") (lit 2) (lit 3)) (lit 5))))
    (is (nil? (rfl-thm "big_add" (ap (c "Nat.add") (lit big) (lit big)) (lit (* 2 big))))
        "evaluated on the literals: unfolding would take 10^30 steps")
    (is (= :value-type-mismatch (rfl-thm "wrong" (ap (c "Nat.add") (lit 2) (lit 3)) (lit 6))))))

(deftest nat-and-bool-have-their-primitive-shape
  (let [env (ind/add-declaration env/empty-env (decl [] 0 ["False" prop []]))]
    (is (= :invalid-primitive
           (refusal #(ind/add-declaration env (decl [] 0 ["Nat" type0 [["Nat.zero" nat] ["Nat.succ" (pi "n" nat (pi "m" nat nat))]]]))))
        "Nat.succ of two arguments")
    (is (= :invalid-primitive
           (refusal #(ind/add-declaration env (decl [] 0 ["Nat" type0 [["Nat.zero" nat] ["Nat.succ" (pi "n" nat nat)]
                                                                     ["Nat.other" nat]]]))))
        "a third constructor")
    (is (= :invalid-primitive
           (refusal #(ind/add-declaration env (decl [] 0 ["Nat" (e/sort l2) [["Nat.zero" nat] ["Nat.succ" (pi "n" nat nat)]]]))))
        "Nat in Type 1")
    (is (= :invalid-primitive
           (refusal #(ind/add-declaration env (decl [] 0 ["Bool" type0 [["Bool.true" bool] ["Bool.false" bool]]]))))
        "true and false swapped")
    (is (= :invalid-primitive (refusal #(tc/add-decl env (axiom "Nat" type0)))))
    (is (= :invalid-primitive (refusal #(tc/add-decl env (axiom "Bool.true" prop)))))))

(deftest string-of-list-has-its-type
  (let [char-t (c "Char")
        list-char (ap (c "List" [l0]) char-t)
        env (-> @prim-base
                (ind/add-declaration (decl ["u"] 1 ["List" (pi "α" (e/sort (l/succ l-u)) (e/sort (l/succ l-u)))
                                                    [["List.nil" (ipi "α" (e/sort (l/succ l-u)) (ap (c "List" [l-u]) (b 0)))]
                                                     ["List.cons" (ipi "α" (e/sort (l/succ l-u))
                                                                       (pi "h" (b 0) (pi "t" (ap (c "List" [l-u]) (b 1))
                                                                                         (ap (c "List" [l-u]) (b 2)))))]]]))
                (ind/add-declaration (decl [] 0 ["Char" type0 [["Char.mk" (pi "n" nat char-t)]]]))
                (ind/add-declaration (decl [] 0 ["String" type0 [["String.mk" (pi "d" list-char (c "String"))]]])))]
    (is (nil? (refusal #(tc/add-decl env (defn* "String.ofList" (pi "d" list-char (c "String")) (c "String.mk")))))
        "List Char -> String")
    (is (= :invalid-primitive
           (refusal #(tc/add-decl env (defn* "String.ofList" (pi "d" list-char list-char) (lam "d" list-char (b 0))))))
        "List Char -> List Char")
    (is (nil? (refusal #(tc/add-decl env (defn* "Char.ofNat" (pi "n" nat char-t) (c "Char.mk"))))))
    (is (= :invalid-primitive (refusal #(tc/add-decl env (defn* "Char.ofNat" (pi "n" nat nat) (lam "n" nat (b 0)))))))))

(defn- tampered
  "d with a well-typed value that breaks its defining equations."
  [d]
  (let [t (:type d), arity (loop [t t, k 0] (if (e/pi? t) (recur (e/binder-body t) (inc k)) k))
        doms (loop [t t, out []] (if (e/pi? t) (recur (e/binder-body t) (conj out (e/binder-type t))) out))
        result (case (str (:name d))
                 ("Nat.beq" "Nat.ble") (c "Bool.true")
                 "Nat.bitwise" (b 1)
                 (b (dec arity)))]
    (assoc d :value (reduce (fn [body dom] (lam "x" dom body)) result (rseq doms)))))

(deftest lean-init-primitives-pass-and-tampered-ones-do-not
  ;; walks Init once more: at each Nat operation, a tampered value is refused first
  (let [ops #{"Nat.add" "Nat.pred" "Nat.sub" "Nat.mul" "Nat.pow" "Nat.mod" "Nat.div" "Nat.gcd" "Nat.beq"
              "Nat.ble" "Nat.bitwise" "Nat.land" "Nat.lor" "Nat.shiftLeft" "Nat.shiftRight"}
        checked (volatile! #{})
        env (reduce (fn [env item]
                      (when (and (= :def (:kind item)) (ops (str (:name item))))
                        (is (= :invalid-primitive (refusal #(tc/add-decl env (tampered item)))) (str (:name item)))
                        (vswap! checked conj (str (:name item))))
                      (ind/add-item env item))
                    env/empty-env @init/decls)]
    (is (= ops @checked))
    (testing "Nat.xor, which this Init lacks, as Lean defines it, and wrong"
      (let [xor-t (pi "a" nat (pi "b" nat nat))
            brec (fn [f t x] (ap (c "Bool.rec" [l1]) (lam "_" bool bool) f t x))
            bxor (lam "a" bool (lam "b" bool (brec (b 0) (brec (c "Bool.true") (c "Bool.false") (b 0)) (b 1))))]
        (is (nil? (refusal #(tc/add-decl env (defn* "Nat.xor" xor-t (ap (c "Nat.bitwise") bxor))))))
        (is (= :invalid-primitive (refusal #(tc/add-decl env (defn* "Nat.xor" xor-t (ap (c "Nat.bitwise") (c "Bool.and"))))))))))
  (testing "the evaluated operations agree with Lean on literals"
    (let [env @init/env
          rfl-ok? (fn [op x y z] (nil? (refusal #(tc/add-decl env (thm "lit" (ap (c "Eq" [l1]) nat (ap (c op) (lit x) (lit y)) (lit z))
                                                                       (ap (c "Eq.refl" [l1]) nat (lit z)))))))]
      (is (rfl-ok? "Nat.gcd" 1071 462 21))
      (is (rfl-ok? "Nat.land" 12 10 8))
      (is (rfl-ok? "Nat.mod" 1000000000000000000007 1000000000 7)))))

(deftest lean-4-33-nat-div-and-mod-pass-and-tampered-ones-do-not
  ;; Lean 4.33's Decidable has isTrue / isFalse and no Bool.Reflects: Nat.decLe is a dite on
  ;; Nat.ble n m = true and Nat.decEq a match on Nat.beq n m (lean4lean's defn₁ / defn₂).
  (let [ops #{"Nat.div" "Nat.mod"}
        checked (volatile! #{})
        swap-const (fn [d from to]
                     (update d :value e/replace (fn [_ _] false)
                             (fn [x _] (when (and (e/const? x) (= (nm from) (e/const-name x))) (c to)))))
        env (reduce (fn [env item]
                      (when (and (= :def (:kind item)) (ops (str (:name item))))
                        (is (= :invalid-primitive (refusal #(tc/add-decl env (tampered item)))) (str (:name item)))
                        (when (= "Nat.div" (str (:name item)))
                          (is (= :invalid-primitive (refusal #(tc/add-decl env (swap-const item "Nat.div.go" "Nat.modCore.go"))))
                              "Nat.div through Nat.modCore.go: well typed, the wrong function"))
                        (vswap! checked conj (str (:name item))))
                      (ind/add-item env item))
                    env/empty-env (export/read-file "test/writ/kernel/fixtures/matcher-values.ndjson.gz"))
        rfl-ok? (fn [op x y z] (nil? (refusal #(tc/add-decl env (thm "lit" (ap (c "Eq" [l1]) nat (ap (c op) (lit x) (lit y)) (lit z))
                                                                   (ap (c "Eq.refl" [l1]) nat (lit z)))))))]
    (is (= ops @checked))
    (is (nil? (env/lookup env (nm "Bool.Reflects"))))
    (is (rfl-ok? "Nat.div" 1000000000000000000007 1000000000 1000000000000))
    (is (rfl-ok? "Nat.mod" 1000000000000000000007 1000000000 7))))

;; --- a model check's certificate (writ-c7d.31) ----------------------------------------------

(defn- counter-mc-kernel
  "The kernel's verdict on the bounded counter's invariant, R in blocks of two states (two
  block laws per transition), with the kernel's certificate built as tamper says:
  (tamper certificate!) in place of writ.lean.reachable/certificate!."
  [tamper]
  (let [sn 'writ.spec-demo.counter-mc-bounded-spec
        e (get @spec/registry sn)
        build reach/certificate!]
    (try (swap! spec/registry update-in [sn :behaviour-model-checks]
                (fn [cs] (conj (vec (butlast cs)) (assoc (last cs) :chunk 2))))
         (with-redefs [reach/certificate! (tamper build)]
           (:kernel (first (:invariants (spec/check sn {:seed 1 :adequacy false :cache false :kernel {}})))))
         (finally (swap! spec/registry assoc sn e)))))

(defn- blocks-at
  "The index of each obligation of hyps its laws discharge block by block."
  [hyps]
  (vec (keep-indexed (fn [j parts] (when (some :pred parts) j)) hyps)))

(deftest a-certificate-is-refused-without-each-block-law-for-its-own-obligation
  (testing "as built, the kernel checks it"
    (is (= :kernel-checked (:status (counter-mc-kernel identity)))))
  (testing "a block law dropped: its block is not covered"
    (is (= :not-checked
           (:status (counter-mc-kernel
                      (fn [build] (fn [G ps ts hyps]
                                    (let [j (first (blocks-at hyps))]
                                      (build G ps ts (update-in hyps [j 0 :theorems] (comp vec rest))))))))))
  (testing "a transition's laws given for another's obligation"
    (is (= :not-checked
           (:status (counter-mc-kernel
                      (fn [build] (fn [G ps ts hyps]
                                    (let [[j k] (blocks-at hyps)
                                          form reach/certificate-form]
                                      ;; the statement as built, the proof of the obligations swapped
                                      (with-redefs [reach/certificate-form
                                                    (fn [G ps ts hyps]
                                                      (let [swapped (assoc hyps j (hyps k) k (hyps j))]
                                                        (concat (butlast (form G ps ts hyps)) [(last (form G ps ts swapped))])))]
                                        (build G ps ts hyps)))))))))))
)