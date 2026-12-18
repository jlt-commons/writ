(ns writ.kernel.reduce-test
  "Ported from Ansatz's test/ansatz/kernel/reducer_test.clj,
  test/ansatz/kernel_reduction_test.clj and the reduction cases of
  test/ansatz/kernel/edge_cases_test.clj (Apache 2.0): weak head normal
  forms, the Nat and string literal extensions, lazy delta and its bounds,
  and the error cases Lean raises, against Lean v4.36.0's type_checker.cpp.
  The Init cases run over writ.kernel.init-env."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.budget :as b]
            [writ.kernel.env :as env]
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
(defn- ipi [x d body] (e/pi x d body :implicit))
(defn- lam [x d body] (e/lam x d body :default))
(defn- ap [f & xs] (e/mk-apps f xs))
(def ^:private b e/bvar)
(defn- lit [k] (e/nat-lit k))
(def ^:private l0 l/zero)
(def ^:private l1 (l/succ l/zero))
(def ^:private prop e/prop)
(def ^:private type0 (e/sort l1))
(def ^:private nat (c "Nat"))

(defn- refusal
  "The :kernel/error f throws, or nil when it returns."
  [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo ex (or (:kernel/error (ex-data ex)) :error))))

(defn- defn* [s type value & {:as more}]
  (merge {:kind :def :name (nm s) :level-params [] :type type :value value :hints 1 :safety :safe
          :all [(nm s)]}
         more))

(defn- axiom [s type] {:kind :axiom :name (nm s) :level-params [] :type type})

(defn- whnf [env x] (tc/whnf (tc/mk-tc env) x))
(defn- whnf-core [env x] (tc/whnf-core (tc/mk-tc env) x))
(defn- def-eq? [env x y] (tc/def-eq? (tc/mk-tc env) x y))

;; --- whnf in the empty environment, and with one definition --------------------------------

(def ^:private id-prop (lam "x" prop (b 0)))

(deftest beta-zeta-mdata
  (let [E env/empty-env, a (c "a"), bb (c "b")]
    (testing "beta"
      (is (= a (whnf E (ap id-prop a))))
      (is (= a (whnf E (ap (lam "x" prop (lam "y" prop (b 1))) a bb))) "several arguments at once")
      (is (= bb (whnf E (ap (lam "x" prop (lam "y" prop (b 0))) a bb))))
      (is (= (lam "y" prop (ap a (b 0))) (whnf-core E (ap (lam "x" prop (lam "y" prop (ap (b 1) (b 0)))) a)))
          "a partial application stops at the lambda"))
    (testing "zeta"
      (is (= a (whnf E (e/let-expr "x" prop a (b 0)))))
      (is (= a (whnf E (e/let-expr "x" prop a (ap id-prop (b 0))))) "let, then beta"))
    (testing "metadata is stripped"
      (is (= a (whnf-core E (e/mdata [["some" "metadata"]] a)))))
    (testing "a free variable reduces to itself, and the result is cached"
      (let [t (tc/mk-tc E), fv (tc/add-local! t 1 "x" prop)]
        (is (= fv (tc/whnf t (ap id-prop fv))))
        (is (= fv (tc/whnf t (ap id-prop fv))))))))

(deftest delta
  (let [a (c "a")
        E (-> env/empty-env (tc/add-decl (axiom "a" prop)))]
    (is (= a (whnf (tc/add-decl E (defn* "myDef" prop a)) (c "myDef"))))
    (testing "a definition with opaque hints still unfolds in whnf; lazy delta unfolds it last"
      (is (= a (whnf (tc/add-decl E (defn* "myOpq" prop a :hints :opaque)) (c "myOpq")))))
    (testing "an opaque declaration does not unfold"
      (let [env (tc/add-decl E {:kind :opaque :name (nm "o") :level-params [] :type prop :value a :all [(nm "o")]})]
        (is (= (c "o") (whnf env (c "o"))))))))

(deftest nat-literal-operations
  (let [E env/empty-env, op (fn [s x y] (whnf E (ap (c s) (lit x) (lit y))))]
    (is (= (lit 4) (whnf E (ap (c "Nat.succ") (lit 3)))))
    (is (= (lit 5) (op "Nat.add" 2 3)))
    (is (= (lit 20) (op "Nat.mul" 4 5)))
    (is (= (lit 2) (op "Nat.sub" 5 3)))
    (is (= (lit 0) (op "Nat.sub" 3 5)) "truncated")
    (is (= (lit 3) (op "Nat.div" 10 3)))
    (is (= (lit 1) (op "Nat.mod" 10 3)))
    (is (= (c "Bool.true") (op "Nat.beq" 5 5)))
    (is (= (c "Bool.false") (op "Nat.beq" 5 3)))
    (is (= (lit 1024) (op "Nat.pow" 2 10)))
    (is (= (lit 1) (op "Nat.pow" 1 16777216)))
    (testing "an exponent or shift past 32 bits is refused"
      (is (= :nat-too-large (refusal #(op "Nat.pow" 1 4294967296))) "whatever the base")
      (is (= :nat-too-large (refusal #(op "Nat.pow" 2 4294967296))))
      (is (= :nat-too-large (refusal #(op "Nat.pow" 2 4294967299))))
      (is (= :nat-too-large (refusal #(op "Nat.shiftLeft" 1 4294967296)))))
    (testing "the left operand decides first: an open left operand leaves the term alone"
      (let [t (tc/mk-tc E), x (ap (c "Nat.add") (tc/add-local! t 1 "n" nat) (lit 1))]
        (is (nil? (r/reduce-nat t x)))))))

(deftest app-spines
  (let [f (c "f"), a (c "a"), bb (c "b"), x (ap f a bb)]
    (is (= f (e/get-app-fn x)))
    (is (= [a bb] (e/get-app-args x)))
    (is (= 2 (e/get-app-num-args x)))
    (is (= (e/app (e/app f a) bb) (e/mk-apps f [a bb])))))

;; --- Init: KS and KT, two one-field structures ---------------------------------------------

(def ^:private st-env
  (delay
    (-> @init/env
        (ind/add-declaration {:lparams [] :nparams 0 :unsafe? false
                              :types [{:name (nm "KS") :type type0 :ctors [{:name (nm "KS.mk") :type (pi "x" nat (c "KS"))}]}]})
        (ind/add-declaration {:lparams [] :nparams 0 :unsafe? false
                              :types [{:name (nm "KT") :type type0 :ctors [{:name (nm "KT.mk") :type (pi "x" nat (c "KT"))}]}]})
        (tc/add-decl (axiom "kax" (c "KS"))))))

(defn- proj0 [x] (e/proj (nm "KS") 0 x))

(deftest projections-are-owner-checked
  (let [env @st-env]
    (testing "reduce_proj_core: a constructor of another structure is not projected"
      (let [x (proj0 (ap (c "KT.mk") (lit 1)))]
        (is (= x (whnf env x)))))
    (testing "projection congruence requires the same structure"
      (is (not (def-eq? env (proj0 (c "kax")) (e/proj (nm "KT") 0 (c "kax"))))))
    (testing "a projection of an unknown constant is an error (env.get)"
      (is (= :unknown-constant (refusal #(whnf env (proj0 (c "KMissing")))))))
    (testing "the projection index is an unsigned 32-bit number"
      (is (= :unknown-constant (refusal #(whnf env (e/proj (nm "KS") 2147483648 (c "KMissing")))))
          "2^31 is an index: the constructor is looked up")
      (let [x (e/proj (nm "KS") 4294967296 (c "KMissing"))]
        (is (= x (whnf env x)) "2^32 is none")))))

(deftest nat-primitives-are-complete-constants
  (let [E @init/env]
    (testing "Nat.add.{0}, Nat.succ.{0} are not the primitives, and no definition at the wrong arity unfolds"
      (doseq [x [(ap (c "Nat.add" [l0]) (lit 2) (lit 3)) (ap (c "Nat.succ" [l0]) (lit 2))]]
        (is (= x (whnf E x)))))
    (is (= (lit 0) (whnf E (ap (c "Nat.shiftRight") (lit 1) (lit 4294967296)))) "shiftRight has no count limit")
    (is (= :nat-too-large (refusal #(whnf E (ap (c "Nat.pow") (lit 1) (lit 4294967296))))))
    (is (= :universe-arity (refusal #(def-eq? E (c "Nat.zero" [l0]) (lit 0))))
        "proof irrelevance infers Nat.zero.{0} and refuses its arity")
    (testing "a recursor applied to the wrong number of universes is not reduced"
      (let [rec (fn [ls] (ap (c "Nat.rec" ls) (lam "n" nat nat) (lit 7) (lam "n" nat (lam "ih" nat (b 0))) (lit 0)))]
        (is (= (lit 7) (whnf E (rec [l1]))))
        (is (= (rec []) (whnf E (rec []))))))))

(deftest int-reduces-through-its-definitions
  (let [E @init/env
        i (fn [k] (ap (c "Int.ofNat") (lit k)))]
    (testing "Int.neg on a bare literal unfolds to Int.rec and sticks there"
      (let [x (whnf E (ap (c "Int.neg") (lit 3)))]
        (is (= (nm "Int.rec") (e/const-name (e/get-app-fn x))))
        (is (= 4 (e/get-app-num-args x)))
        (is (= (lit 3) (last (e/get-app-args x))))))
    (is (def-eq? E (ap (c "Int.add") (i 2) (i 3)) (i 5)))
    (is (def-eq? E (ap (c "Int.mul") (ap (c "Int.negSucc") (lit 6)) (i 3)) (ap (c "Int.negSucc") (lit 20))))))

(deftest kernel-errors-propagate-out-of-proof-irrelevance
  ;; equivalent, structurally different universes: no quick answer, so proof irrelevance
  ;; infers the unknown constant
  (let [u (l/param (nm "u")), v (l/param (nm "v"))]
    (is (= :unknown-constant
           (refusal #(def-eq? @init/env (c "KUnknown" [(l/max (l/succ u) (l/succ v))])
                              (c "KUnknown" [(l/max (l/succ v) (l/succ u))])))))))

;; --- lazy delta ----------------------------------------------------------------------------

(defn- alias-chain [env prefix type base k]
  (reduce (fn [env i] (tc/add-decl env (defn* (str prefix i) type (if (zero? i) base (c (str prefix (dec i)))) :hints (inc i))))
          env (range k)))

(deftest lazy-delta-has-no-step-cutoff-and-is-charged
  (let [aliases (alias-chain @init/env "kalias" nat (c "Nat.zero") 10002)
        proj-aliases (alias-chain @st-env "kpa" (c "KS") (ap (c "KS.mk") (lit 1)) 10002)]
    (testing "a 10,001-alias chain, plain and under a projection"
      (is (def-eq? aliases (c "kalias10001") (c "Nat.zero")))
      (is (def-eq? proj-aliases (proj0 (c "kpa10001")) (proj0 (c "kpa0")))))
    (testing "every lazy unfolding costs fuel"
      (is (= :out-of-fuel (refusal #(tc/def-eq? (tc/mk-tc aliases {:fuel 1000}) (c "kalias10001") (c "Nat.zero")))))
      (is (= :out-of-fuel (refusal #(tc/def-eq? (tc/mk-tc proj-aliases {:fuel 1000})
                                                (proj0 (c "kpa10001")) (proj0 (c "kpa0")))))))
    (testing "an unchecked cyclic alias exhausts the fuel in both loops"
      (let [cyc (-> @st-env (env/add-constant (defn* "kcyc" nat (c "kcyc"))) (env/add-constant (defn* "kcycS" (c "KS") (c "kcycS"))))]
        (is (= :out-of-fuel (refusal #(tc/def-eq? (tc/mk-tc cyc {:fuel 20000}) (c "kcyc") (c "Nat.zero")))))
        (is (= :out-of-fuel (refusal #(tc/def-eq? (tc/mk-tc cyc {:fuel 20000}) (proj0 (c "kcycS")) (proj0 (c "kax"))))))))))

(deftest succ-chains-compare-without-stack
  (let [k 100000
        chain (reduce (fn [x _] (ap (c "Nat.succ") x)) (lit 0) (range k))]
    (is (def-eq? @init/env chain (lit k)))
    (is (not (def-eq? @init/env chain (lit (inc k)))))))

(deftest a-nested-comparison-keeps-the-outer-pair
  ;; ka an axiom, kb := ka, kh : ka = kb; q is K-like Eq.rec over kh.  Reducing q inside
  ;; the Nat shortcut compares ka = kb with ka = ka; that inner comparison must not replace
  ;; the outer pair
  (let [eq1 (c "Eq" [l1])
        env (-> @init/env (tc/add-decl (axiom "ka" nat)) (tc/add-decl (defn* "kb" nat (c "ka")))
                (tc/add-decl (axiom "kh" (ap eq1 nat (c "ka") (c "kb")))))
        motive (lam "x" nat (lam "h" (ap eq1 nat (c "ka") (b 0)) nat))
        q (ap (c "Eq.rec" [l1 l1]) nat (c "ka") motive (c "ka") (c "kb") (c "kh"))]
    (is (def-eq? env q (c "ka")))
    (is (not (def-eq? env (ap (c "Nat.succ") q) (c "ka"))))))

(deftest k-reduction-on-a-local-proof
  ;; Ansatz's version puts a universe metavariable in the index; there are none here
  (let [eq1 (c "Eq" [l1])
        t (tc/mk-tc @init/env)
        h (tc/add-local! t (tc/fresh-fvar-id! t) "h" (ap eq1 nat (lit 5) (lit 5)))
        motive (lam "x" nat (lam "h" (ap eq1 nat (lit 5) (b 0)) nat))]
    (is (= (lit 7) (tc/whnf t (ap (c "Eq.rec" [l1 l1]) nat (lit 5) motive (lit 7) (lit 5) h)))
        "K: the proof of 5 = 5 is Eq.refl, the recursor its minor")
    (let [h2 (tc/add-local! t (tc/fresh-fvar-id! t) "h2" (ap eq1 nat (lit 5) (lit 6)))
          x (ap (c "Eq.rec" [l1 l1]) nat (lit 5) motive (lit 7) (lit 6) h2)]
      (is (= x (tc/whnf t x)) "K does not apply to a proof of 5 = 6"))))

;; --- inference ----------------------------------------------------------------------------

(deftest inference-shapes
  (let [E @init/env]
    (testing "the declared type, outParam not stripped"
      (let [env (tc/add-decl E (axiom "kOut" (ap (c "outParam" [l1]) nat)))]
        (is (= (ap (c "outParam" [l1]) nat) (tc/infer-type (tc/mk-tc env) (c "kOut"))))))
    (is (= :loose-bvar (refusal #(tc/infer-type (tc/mk-tc E) (ap (c "Nat.succ") (b 0))))))
    (testing "mk_binding keeps a let only when its variable occurs"
      ;; let x : Type := Nat; let y : Nat := 0; fun z : x => z  :  let x : Type := Nat; x → x
      (let [term (e/let-expr "x" type0 nat (e/let-expr "y" nat (lit 0) (lam "z" (b 1) (b 0))))]
        (is (r/expr-eq? (e/let-expr "x" type0 nat (pi "z" (b 0) (b 1))) (tc/infer-type (tc/mk-tc E) term)))))))

;; --- string literals ----------------------------------------------------------------------

(defn- char-list [cps]
  (reduce (fn [acc cp] (ap (c "List.cons" [l0]) (c "Char") (ap (c "Char.ofNat") (lit cp)) acc))
          (ap (c "List.nil" [l0]) (c "Char")) (reverse cps)))

(deftest string-literals
  (testing "expanded only against String.ofList xs: here String.ofList ignores its argument"
    ;; assembled with env/add-constant: Nat and Char.ofNat as axioms are not admissible, the names are reserved
    (let [u (nm "u"), tu (e/sort (l/succ (l/param u))), lst (fn [a] (ap (c "List" [(l/param u)]) a))
          ax (fn [env s lps ty] (env/add-constant env {:kind :axiom :name (nm s) :level-params (mapv nm lps) :type ty}))
          env (-> env/empty-env (ax "Nat" [] type0) (ax "String" [] type0) (ax "Char" [] type0)
                  (ax "Char.ofNat" [] (pi "n" nat (c "Char"))) (ax "List" ["u"] (pi "a" tu tu))
                  (ax "List.nil" ["u"] (ipi "a" tu (lst (b 0))))
                  (ax "List.cons" ["u"] (ipi "a" tu (pi "h" (b 0) (pi "t" (lst (b 1)) (lst (b 2))))))
                  (ax "s0" [] (c "String"))
                  (env/add-constant (defn* "String.ofList" (pi "l" (ap (c "List" [l0]) (c "Char")) (c "String"))
                                           (lam "l" (ap (c "List" [l0]) (c "Char")) (c "s0")))))]
      (is (not (def-eq? env (e/str-lit "a") (c "s0"))))))
  (testing "by code point: U+1D538 is one Char, not two UTF-16 units"
    (let [E @init/env]
      (is (def-eq? E (e/str-lit "𝔸") (ap (c "String.ofList") (char-list [120120]))))
      (is (not (def-eq? E (e/str-lit "𝔸") (ap (c "String.ofList") (char-list [55349 56632])))))
      (is (def-eq? E (e/str-lit "ab") (ap (c "String.ofList") (char-list [97 98])))))))

;; --- errors after unfolding ---------------------------------------------------------------

(deftest wrong-arity-after-unfolding-is-an-error
  (testing "kg unfolds to kf.{0}, no delta candidate; the comparison's inference refuses it"
    (let [env (-> @init/env (tc/add-decl (defn* "kf" nat (c "Nat.zero") :hints 5))
                  (env/add-constant (defn* "kg" nat (c "kf" [l0]))))]
      (is (= :universe-arity (refusal #(def-eq? env (c "kg") (c "Nat.zero")))))))
  (testing "the same through structure eta"
    (let [env (-> @st-env (tc/add-decl (defn* "kfS" (c "KS") (ap (c "KS.mk") (lit 0)) :hints 5))
                  (env/add-constant (defn* "kgS" (c "KS") (c "kfS" [l0]))))]
      (is (= :universe-arity (refusal #(def-eq? env (c "kgS") (ap (c "KS.mk") (lit 1)))))))))

;; --- the local context --------------------------------------------------------------------

(deftest locals-keep-a-fixed-type
  (let [t (tc/mk-tc @init/env)]
    (tc/add-local! t 5 "x" nat)
    (tc/add-local! t 5 "x" nat)
    (is (= :invalid-local (refusal #(tc/add-local! t 5 "x" (c "Bool")))))
    (is (= :invalid-local (refusal #(tc/add-local! t tc/fresh-base "y" nat))) "the checker's own range")
    (let [id (tc/fresh-fvar-id! t)]
      (tc/add-local! t id "z" nat)
      (is (= nat (tc/infer-type t (e/fvar id)))))))

(deftest structure-eta-on-a-recursor-major
  ;; to_cnstr_when_structure expands p : Prod Nat Nat to mk p.1 p.2, so casesOn computes
  (let [t (tc/mk-tc @init/env)
        prod-nn (ap (c "Prod" [l0 l0]) nat nat)
        p (tc/add-local! t (tc/fresh-fvar-id! t) "p" prod-nn)]
    (is (= (e/proj (nm "Prod") 0 p)
           (tc/whnf t (ap (c "Prod.casesOn" [l1 l0 l0]) nat nat (lam "q" prod-nn nat) p
                          (lam "a" nat (lam "b" nat (b 1)))))))))

;; --- edge cases over Init -----------------------------------------------------------------

(deftest edge-case-reductions
  (let [E @init/env]
    (is (= (lit 4) (whnf E (ap (c "Nat.succ") (lit 3)))))
    (is (= (lit 42) (whnf E (ap (lam "x" nat (b 0)) (lit 42)))))
    (is (= (lit 5) (whnf E (e/let-expr "x" nat (lit 5) (b 0)))))
    (is (= (c "Nat.add") (whnf-core E (c "Nat.add"))) "whnf-core does not unfold")
    (is (def-eq? E (ap (c "Nat.add") (lit 2) (lit 3)) (lit 5)))
    (is (def-eq? E (ap (c "Nat.mul") (lit 3) (lit 4)) (lit 12)))
    (is (not (def-eq? E (lit 1) (lit 2))))))

;; --- heartbeats: the deadline, Lean's maxHeartbeats ---------------------------------------

(defn- ms-since [t0] (quot (- (System/nanoTime) t0) 1000000))

(deftest a-check-past-its-deadline-stops
  (let [cyc (env/add-constant @init/env (defn* "kcycd" nat (c "kcycd")))
        chain (reduce (fn [x _] (ap (c "Nat.succ") x)) (lit 0) (range 20000))]
    (testing "an unchecked cyclic alias with no fuel runs until the deadline, then stops"
      (let [t0 (System/nanoTime)]
        (is (= :deadline (binding [b/*deadline* (+ t0 300000000)]
                           (refusal #(def-eq? cyc (c "kcycd") (c "Nat.zero"))))))
        ;; a deadline is a clock, so this is timed; the bound is loose, as a loaded machine
        ;; stretches the last heartbeats and the unwind, and what it guards is that the check stops
        (is (< (ms-since t0) 10000) "soon after the budget, not run on")))
    (testing "inference over a large term polls it too (Lean's infer_type_core)"
      (is (= :deadline (binding [b/*deadline* (- (System/nanoTime) 1)]
                         (refusal #(tc/check (tc/mk-tc @init/env) chain))))))
    (testing "an admission past its deadline adds nothing"
      (is (= :deadline (binding [b/*deadline* (- (System/nanoTime) 1)]
                         (refusal #(tc/add-decl cyc (defn* "kdl" nat (ap (c "Nat.add") chain chain))))))))
    (testing "with no deadline, or one not reached, the same checks run as before"
      (is (some? (tc/check (tc/mk-tc @init/env) chain)))
      (is (some? (binding [b/*deadline* (+ (System/nanoTime) 60000000000)]
                   (tc/check (tc/mk-tc @init/env) chain)))))))

(deftest a-check-past-its-heartbeats-stops
  ;; writ-49w: the budget is counted, so where a check stops does not depend on the machine
  (let [cyc (env/add-constant @init/env (defn* "kcych" nat (c "kcych")))
        chain (reduce (fn [x _] (ap (c "Nat.succ") x)) (lit 0) (range 20000))
        spent (fn [n f] (let [hb (volatile! n)]
                          [(binding [b/*heartbeats* hb] (refusal f)) (- n @hb)]))]
    (testing "an unchecked cyclic alias with no fuel runs until its heartbeats are spent, then stops"
      (is (= [:heartbeats 100001] (spent 100000 #(def-eq? cyc (c "kcych") (c "Nat.zero"))))))
    (testing "a check spends the same heartbeats every time"
      (let [[r n] (spent 100000000 #(tc/check (tc/mk-tc @init/env) chain))]
        (is (nil? r))
        (is (pos? n))
        (is (= [nil n] (spent 100000000 #(tc/check (tc/mk-tc @init/env) chain))))
        (testing "and a budget of one fewer stops it"
          (is (= :heartbeats (first (spent (dec n) #(tc/check (tc/mk-tc @init/env) chain))))))))
    (testing "an admission past its heartbeats adds nothing"
      (is (= :heartbeats (first (spent 10 #(tc/add-decl cyc (defn* "kdh" nat (ap (c "Nat.add") chain chain))))))))))

(deftest many-small-checks-past-the-deadline-stop
  ;; each check is short, on a fresh checker: the heartbeats are counted across checkers, so
  ;; a loop of them, each failure caught, stops all the same
  (binding [b/*deadline* (- (System/nanoTime) 1)]
    (let [outcomes (vec (repeatedly 2000 #(refusal (fn [] (def-eq? @init/env (ap (c "Nat.add") (lit 1) (lit 1)) (lit 2))))))
          first-stop (count (take-while nil? outcomes))]
      (is (< first-stop 1024) "the first stop comes within a clock read's 1024 heartbeats")
      (is (every? #{:deadline} (drop first-stop outcomes)) "and every check after it stops"))))

(deftest a-checkers-caches-stay-bounded
  ;; writ-c7d.137: one comparison in a law of quint-lock-mutex-spec ran a million steps and
  ;; kept every whnf, type and def-eq pair it met, past a gigabyte before it ended.  A cache
  ;; that reaches its bound starts again empty, so a check's memory is bounded whatever its
  ;; heartbeats; a lookup after that recomputes the same answer
  (let [m (r/em-new)
        s (r/ps-new)
        n (* 3 r/cache-entries)]
    (doseq [i (range n)]
      (r/em-put! m (lit i) i)
      (r/ps-add! s (lit i) (lit (inc i))))
    (is (<= (long (aget ^objects m 2)) r/cache-entries))
    (is (<= (long (aget ^objects s 2)) r/cache-entries))
    (is (= (dec n) (r/em-get m (lit (dec n)))))
    (is (r/ps-contains? s (lit (dec n)) (lit n)))))
