(ns writ.lean.clj-model.literal
  "Shared literals: a constant Clojure value defined once in the env as a kernel constant
  `CljM.lit.<sha>` : CljM.V, which the laws that read it refer to by name instead of each
  carrying the value as a literal of its own (the model checker's reachable set, read by
  every law of its certificate).

  The constant's value is the value's `CljM.V`, the term `writ.lean.clj-model/encode`
  gives, built here directly as a kernel term rather than elaborated: the elaborator takes
  tens of milliseconds a state, the direct term none.  Built directly: nil, booleans,
  integers (`Int.ofNat n`, `Int.negSucc n`: the constructors `OfNat.ofNat Int n` and
  `-` reduce to), strings, keywords, symbols, map entries, maps, sets, vectors, lists and
  seqs, by the same constructors and in the same order as `encode`; a double, a char or a
  record is elaborated from `encode`'s term.  The kernel admits the definition, so the
  constant is well typed whatever is built; that it is the value's encoding is tested
  (writ.lean.clj-model-literal-test: definitionally equal to the elaborated term).

  The name is the SHA-256 of the printed `encode` term, which tells apart values that print
  alike (a list and a seq, a vector and a map entry), so one name is one value: a law that
  refers to it says what inlining the value would say.

  Trusted for meaning as the translator is (docs/trusted-base.md)."
  (:require [writ.hash :as hash]
            [writ.lean.clj-model :as m]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.surface.elaborate :as elab]))

(def ^:private const-of (memoize (fn [s] (e/const' (name/from-string s) []))))

(defn- ctor [c] (const-of (str "CljM.V." c)))

(defn- app [f & args] (reduce e/app f args))

(defn- elaborated [x] (elab/elaborate-in-context (a/env) {} (m/encode x) nil))

(declare value-expr)

(defn- chain [xs] (reduce (fn [acc y] (app (ctor "vcons") (value-expr y) acc)) (ctor "vnil") (reverse xs)))

(defn- entries [kvs]
  (reduce (fn [acc [k v]] (app (ctor "ventry") (value-expr k) (value-expr v) acc)) (ctor "vnil") (reverse kvs)))

(defn- int-expr [x]
  (let [x (bigint x)]
    (if (neg? x)
      (app (const-of "Int.negSucc") (e/lit-nat (- (- x) 1)))
      (app (const-of "Int.ofNat") (e/lit-nat x)))))

(defn value-expr
  "The kernel term of the `CljM.V` of Clojure value x: `encode`'s term, built directly where
  it can be (see the namespace doc).  Throws for a value with no model."
  [x]
  (cond
    (nil? x) (ctor "vnil")
    (boolean? x) (app (ctor "vbool") (const-of (if x "Bool.true" "Bool.false")))
    (integer? x) (app (ctor "vlong") (int-expr x))
    (string? x) (app (ctor "vstr") (e/lit-str x))
    (keyword? x) (if (m/round-trippable-kw? x)
                   (app (ctor "vkw") (e/lit-str (subs (str x) 1)))
                   (throw (ex-info "clj-model: keyword is not uniquely determined by (str x)"
                                   {:kind :clj/refused :reason :unmodelled-form :form x})))
    (symbol? x) (if (m/round-trippable-sym? x)
                  (app (ctor "vsym") (e/lit-str (str x)))
                  (throw (ex-info "clj-model: symbol is not uniquely determined by (str x)"
                                  {:kind :clj/refused :reason :unmodelled-form :form x})))
    (map-entry? x) (app (ctor "vment") (value-expr (key x)) (value-expr (val x)))
    (record? x) (elaborated x)
    (m/sorted-coll? x) (elaborated x)   ; refused
    (map? x) (app (ctor (name (m/map-ctor x))) (entries (seq x)))
    (set? x) (app (ctor "vset") (chain x))
    (vector? x) (app (ctor "vvec") (chain x))
    (list? x) (app (ctor "vlist") (chain x))
    (seq? x) (app (ctor "vlseq") (const-of "Bool.true") (chain x))
    :else (elaborated x)))

(def ^:private named
  ;; [value name] of the values named lately, compared by identity: a law's literal is the
  ;; same object each law reads, so its encoding is printed and hashed once
  (atom ()))

(defn- name-of [x]
  (or (some (fn [[v n]] (when (identical? v x) n)) @named)
      (let [n (str "CljM.lit." (hash/sha256 (hash/pr-full (m/encode x))))]
        (swap! named #(take 16 (cons [x n] %)))
        n)))

(defn shared!
  "The name of the constant whose value is x's `CljM.V`, defined in the current env (checked
  by the kernel) when it is not there yet."
  [x]
  ;; encode writes a NaN or an infinity, as 0.0 / 0.0 and 1.0 / 0.0; a law's literal holding
  ;; one is still refused, as before encode took them (the prover takes values NaN-free,
  ;; writ-c7d.111)
  (when (some #(and (double? %) (or (Double/isNaN %) (Double/isInfinite %))) (tree-seq coll? seq x))
    (throw (ex-info "clj-model: a NaN or an infinity has no literal" {:x x})))
  (let [n (name-of x)
        nm (name/from-string n)]
    (when-not (env/lookup @state/lean-env nm)
      (swap! state/lean-env env/check-constant
             (env/mk-def nm [] (const-of "CljM.V") (value-expr x) :hints {:regular 1})))
    n))
