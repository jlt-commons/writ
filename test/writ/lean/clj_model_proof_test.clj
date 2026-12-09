(ns writ.lean.clj-model-proof-test
  "Proof support for the Clojure model: the `clj_model` simp set (constructor lemmas generated
   by kernel evaluation, dec_enc lemmas), conformance without a script, the :ported path and
   the trust report. Left out: Ansatz's paranoid runtime and the compiled code of a port (writ
   has no code generation), and the Value-typed corpus rows.

  Ported from Ansatz's test/ansatz/clj_model_proof_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.attrs :as attrs]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.proof :as pf]
            [writ.lean.clj-model-support :as s :refer [lookup]]))

(def corpus
  "Scalar functions: [name params ret source conforms?]. The conforming ones are proved by the
   default script; the others are not (each has a witness: a throw, or nil for an Int). Past
   long range Jolt's boxed arithmetic promotes, and so does the model: `(+ x 1)` conforms."
  '[[pc-clamp [x :- Int, lo :- Int, hi :- Int] Int (fn [x lo hi] (cond (< x lo) lo (> x hi) hi :else x)) true]
    [pc-sign [x :- Int] Int (fn [x] (cond (pos? x) 1 (neg? x) -1 :else 0)) true]
    [pc-max2 [a :- Int, b :- Int] Int (fn [a b] (if (> a b) a b)) true]
    [pc-andnot [a :- Bool, b :- Bool] Bool (fn [a b] (and a (not b))) true]
    [pc-or [a :- Bool, b :- Bool] Bool (fn [a b] (or a b)) true]
    [pc-same [s :- String, t :- String] String (fn [s t] (if (= s t) "same" s)) true]
    [pc-bounded [x :- Int] Int (fn [x] (if (< x 100) (if (> x -100) (* 2 x) 0) 0)) true]
    [pc-small-inc [x :- Int] Int (fn [x] (if (and (< x 1000) (> x -1000)) (inc x) x)) true]
    [pc-nat1 [n :- Nat] Nat (fn [n] (if (zero? n) 1 n)) true]
    [pc-nat-dec [n :- Nat] Nat (fn [n] (if (pos? n) (dec n) 0)) true]
    [pc-pick [b :- Bool, x :- Int, y :- Int] Int (fn [b x y] (if b x y)) true]
    [pc-nz [x :- Int] Bool (fn [x] (not= x 0)) true]
    [pc-inrange [x :- Int, lo :- Int] Bool (fn [x lo] (and (>= x lo) (<= x 100))) true]
    [pc-when-pos [x :- Int] Int (fn [x] (if-let [y (when (pos? x) x)] y 0)) true]
    [pc-abs [x :- Int] Int (fn [x] (if (neg? x) (- x) x)) true]
    [pc-succ [x :- Int] Int (fn [x] (+ x 1)) true]
    [pc-checked [x :- Int] Int (fn [x] (if (neg? x) (throw (ex-info "neg" {})) (+ x 1))) false]
    [pc-when [x :- Int] Int (fn [x] (when (pos? x) x)) false]])

(def ^:private this-ns 'writ.lean.clj-model-proof-test)

(defn- setup [f]
  (s/setup
   (fn []
     (doseq [[n params ret src _] corpus] (b/define-modelled! n params ret src this-ns))
     (b/define-modelled! 'pc-port '[x :- Int] 'Int '(fn [x] (cond (pos? x) 1 (neg? x) -1 :else 0)) this-ns)
     (b/define-modelled! 'pc-tr-succ '[x :- Int] 'Int '(fn [x] (if (neg? x) (throw (ex-info "neg" {})) (+ x 1))) this-ns)
     (b/define-modelled! 'pc-tr-clamp '[x :- Int] 'Int '(fn [x] (if (> x 10) 10 x)) this-ns)
     (binding [*ns* (the-ns this-ns) a/*verbose* false]
       (eval '(writ.lean.core/defn pc-port-dsl [x :- Int] Int (if (> x 0) 1 (if (< x 0) -1 0))))
       (eval '(writ.lean.core/defn pc-use-port [x :- Int] Int (+ (pc-port x) 1))))
     ;; Ansatz's plain a/foreign (an axiom); writ has no a/foreign, so the axiom is added directly
     (swap! state/lean-env env/check-constant
            (env/mk-axiom (name/from-string "pc-tr-axiom") [] (e/forall' "x" (e/const' (name/from-string "Int") [])
                                                                          (e/const' (name/from-string "Int") []) :default)))
     (binding [*ns* (the-ns this-ns) a/*verbose* false]
       (eval '(writ.lean.core/defn pc-tr-use [x :- Int] Int (+ (pc-tr-succ x) (+ (pc-tr-clamp x) (pc-tr-axiom x))))))
     (f))))

(use-fixtures :once setup)

(defn- conforms! [f]
  (try (binding [a/*verbose* false] (b/prove-conforms! f [])) (catch Exception _ :open)))

(defn- stmt [n] (e/->string (:type (lookup n))))

;; ── Named simp sets ─────────────────────────────────────────────────────────────────────

(deftest a-simp-set-name-means-its-members
  (binding [a/*verbose* false *ns* (the-ns this-ns)]
    (eval '(writ.lean.core/defn pc-twice [n :- Nat] Nat (+ n n)))
    (swap! state/lean-env attrs/add-to-simp-set "pc_set" ["pc-twice"])
    (is (= ["pc-twice"] (attrs/simp-set (a/env) "pc_set")))
    (is (nil? (attrs/simp-set (a/env) "no_such_set")))
    (a/prove-theorem 'pc-twice-two [] '(= Nat (pc-twice 2) 4) '[(simp [pc_set])])
    (is (some? (lookup "pc-twice-two")))))

;; ── The clj_model simp set ──────────────────────────────────────────────────────────────

(deftest constructor-lemmas-by-kernel-evaluation
  (pf/prepare! "pc-clamp.clj" (:codecs (b/info 'pc-clamp)) (:ret-codec (b/info 'pc-clamp)))
  (let [members (set (attrs/simp-set (a/env) pf/simp-set))]
    (testing "one lemma per op and constructor pattern, refined only where the op is stuck"
      (is (re-find #"CljM.lt \(CljM.V.vlong #1\) \(CljM.V.vlong #0\)\) \(Option.some.*CljM.V.vbool"
                   (stmt "CljM.lt.ctor_vlong_vlong")))
      (is (re-find #"\(CljM.lt CljM.V.vnil #0\) \(Option.none" (stmt "CljM.lt.ctor_vnil_x"))
          "the second argument is not refined where the first decides")
      (is (re-find #"CljM.truthy \(CljM.V.vbool #0\)\) #0" (stmt "CljM.truthy.ctor_vbool")))
      (is (re-find #"CljM.encInt #0\) \(CljM.V.vlong #0\)" (stmt "CljM.encInt.ctor_x"))
          "an encoder's lemma unfolds it to its constructor"))
    (testing "the lemmas are theorems in the clj_model set"
      (doseq [n ["CljM.lt.ctor_vlong_vlong" "CljM.gt.ctor_vlong_vlong" "CljM.decInt.ctor_vlong"]]
        (is (= :thm (:kind (lookup n))) n)
        (is (contains? members n) n)))
    (testing "dec (enc x) = some x for the scalar codecs"
      (is (contains? members "CljM.decInt_encInt")))))

(deftest equality-goes-through-its-fuel
  (pf/prepare! "pc-same.clj" (:codecs (b/info 'pc-same)) (:ret-codec (b/info 'pc-same)))
  (is (re-find #"CljM.eq \(CljM.V.vstr #1\) \(CljM.V.vstr #0\)\) \(Option.some.*Decidable.decide \(Eq.\{1\} String #1 #0\)"
               (stmt "CljM.eq.ctor_vstr_vstr")))
  (testing "two doubles: the evaluation keeps Init's Float model folded (it never finished unfolded)"
    (is (re-find #"CljM.eq \(CljM.V.vdouble #1\) \(CljM.V.vdouble #0\)" (stmt "CljM.eq.ctor_vdouble_vdouble")))))

(deftest dec-enc-round-trips
  (pf/prepare! "pc-nat1.clj" (:codecs (b/info 'pc-nat1)) (:ret-codec (b/info 'pc-nat1)))
  (is (some? (lookup "CljM.decNat_encNat")))
  (pf/prepare! "pc-andnot.clj" (:codecs (b/info 'pc-andnot)) (:ret-codec (b/info 'pc-andnot)))
  (is (some? (lookup "CljM.decBool_encBool"))))

;; ── Conformance without a script ─────────────────────────────────────────────────────────

(deftest default-script-proves-the-conforming-corpus
  (doseq [[f _ _ _ conforms?] corpus]
    (testing (str f)
      (is (= (if conforms? :proved :open) (conforms! f)))
      (is (= (if conforms? :proved :tested) (b/status f)))
      (when conforms?
        (is (some? (lookup (str f ".spec"))) "f.spec from the generic lemma")
        (is (not-any? #{"sorryAx"} (a/collect-axioms (str f ".spec"))))))))

(def ^:private edges
  {'Int [0 1 -1 2 99 100 -100 999 1000 -1000 Long/MAX_VALUE Long/MIN_VALUE]
   'Nat [0 1 2 Long/MAX_VALUE]
   'Bool [true false]
   'String ["" "a" "same" "😀"]})

(deftest proved-agrees-with-jolt
  ;; :proved claims the model answers on every input of the declared types. On the edges of
  ;; those types the kernel's model and the Jolt function must agree; a conforming function
  ;; also answers on every edge
  (doseq [[f params _ src conforms?] corpus]
    (let [types (map last (partition 3 params))
          inputs (reduce (fn [acc t] (for [xs acc x (edges t)] (conj xs x))) [[]] types)
          {:keys [counts]} (s/check-model f (eval src) inputs)
          {:keys [model-name arity]} (b/info f)
          ;; a witness: the model makes no claim, or answers nil where the type wants an Int
          witness? (fn [args] (let [c (s/model-call model-name arity args)] (or (nil? c) (nil? (:some c)))))]
      (is (zero? (:model-bug counts)) (str f))
      (if conforms?
        (is (= (count inputs) (:agree counts)) (str f " answers everywhere"))
        (is (some witness? inputs) (str f " has a witness"))))))

;; ── :ported ──────────────────────────────────────────────────────────────────────────────

(deftest porting-swaps-in-the-dsl-function
  (is (= :clj-model/not-proved
         (:kind (try (b/port! 'pc-port 'pc-port-dsl []) nil
                     (catch clojure.lang.ExceptionInfo ex (ex-data ex)))))
      "porting needs :proved first")
  (is (= :proved (conforms! 'pc-port)))
  (is (= :ported (binding [a/*verbose* false] (b/port! 'pc-port 'pc-port-dsl []))))
  (is (= :ported (b/status 'pc-port)))
  (is (some? (lookup "pc-port.ported")))
  (is (= {"pc-port" :ported} (:modelled (pf/trust-report 'pc-use-port)))))

;; ── Trust report ─────────────────────────────────────────────────────────────────────────

(deftest trust-report-shows-tested-dependencies
  (binding [a/*verbose* false]
    (a/prove-theorem 'pc-tr-thm '[x :- Int] '(= Int (pc-tr-use x) (pc-tr-use x)) '[(rfl)]))
  (let [r (pf/trust-report 'pc-tr-thm)]
    (is (= {"pc-tr-clamp" :tested "pc-tr-succ" :tested} (:modelled r)))
    (is (= ["pc-tr-clamp" "pc-tr-succ"] (:tested r)))
    (is (= ["pc-tr-axiom"] (:other (:axioms r))) "an axiom is listed"))
  (is (= :proved (conforms! 'pc-tr-clamp)))
  (is (= ["pc-tr-succ"] (:tested (pf/trust-report 'pc-tr-thm))) "pc-tr-succ does not conform (it throws on a negative): it stays :tested"))

;; ── Fixes the default script needed ──────────────────────────────────────────────────────

(deftest negative-int-literals-in-comparisons-are-int-literals
  ;; `(<= -9223372036854775808 i)` in a Bool position: an Int literal is `Int.ofNat k` or
  ;; `Int.negSucc k` with k natural; a negative Nat literal inside `Int.ofNat` is not one
  (let [lits (volatile! [])]
    (letfn [(walk [x] (case (e/tag x)
                        :lit-nat (vswap! lits conj (e/lit-nat-val x))
                        :app (do (walk (e/app-fn x)) (walk (e/app-arg x)))
                        :lam (do (walk (e/lam-type x)) (walk (e/lam-body x)))
                        nil))]
      (walk (:value (lookup "CljM.inLong"))))
    (is (seq @lits))
    (is (every? #(not (neg? %)) @lits))))

(deftest omega-handles-long-min
  (binding [a/*verbose* false]
    (a/prove-theorem 'pc-omega-min '[x :- Int, h1 :- (< -100 x),
                                     h :- (Not (<= (Int.negSucc 9223372036854775807) (* 2 x)))]
                     'False '[(omega)]))
  (is (some? (lookup "pc-omega-min"))))

(deftest repeat-tactic
  (binding [a/*verbose* false]
    (a/prove-theorem 'pc-repeat '[p :- Prop, q :- Prop, hp :- p, hq :- q] '(And p (And p q))
                     '[(repeat (any_goals (constructor))) (all_goals (assumption))]))
  (is (some? (lookup "pc-repeat"))))
