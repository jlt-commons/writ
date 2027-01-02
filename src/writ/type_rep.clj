(ns writ.type-rep
  "One type-representation table for writ.

  Consolidates per-type runtime representations, test.check generators, runtime
  conformer predicates, Clojure conformer forms, and kernel codec / value
  descriptors in one place so `writ.spec.gen`, `writ.spec.prop`,
  `writ.spec.interface`, `writ.lean.clj-model.boundary`, and
  `writ.lean.clj-model.laws` (`cases`, `value-desc`, `conform-form`) all derive
  from a single source of truth."
  (:require [clojure.test.check.generators :as gen]))

;; ── Shared base generators ──────────────────────────────────────────────────────────────

(defrecord Drawn [a b])

(def any-string
  "Mostly words, but now and then printable ASCII with tabs and newlines,
  so code that trims, splits or escapes meets what it is there for, and
  now and then one of a few short strings, so two strings generated apart
  are sometimes the same, as two small integers often are: an email
  already taken, a name looked up."
  (gen/frequency [[3 gen/string-alphanumeric]
                  [1 (gen/elements ["" "a" "b" "ab"])]
                  [1 (gen/fmap #(apply str %)
                               (gen/vector (gen/frequency [[8 gen/char-ascii]
                                                           [1 (gen/elements [\tab \newline])]])))]]))

(def finite-double
  (gen/double* {:NaN? false :infinite? false}))

(def nan-double
  "A ! float/double type's values take in NaN and the infinities."
  (gen/frequency [[8 finite-double]
                  [2 (gen/return ##NaN)]
                  [1 (gen/elements [##Inf ##-Inf])]]))

(def ^:private edge-values
  "The values code most often gets wrong: nothing, the empty ones, zero
  and the infinities."
  (gen/elements [nil false true 0 "" [] {} #{} () :k 0.0 ##Inf ##-Inf]))

(def ^:private scalar-values
  (gen/one-of [gen/small-integer gen/large-integer finite-double any-string gen/keyword
               gen/keyword-ns gen/symbol gen/char gen/boolean]))

(defn- any-value* [nan?]
  (let [leaf (gen/frequency (cond-> [[3 edge-values] [4 scalar-values]]
                              nan? (conj [2 (gen/return ##NaN)])))
        colls (fn [inner]
                (gen/one-of [(gen/vector inner 0 3)
                             (gen/fmap #(apply list %) (gen/vector inner 0 3))
                             (gen/set inner {:max-elements 3})
                             (gen/map (gen/one-of [gen/keyword gen/small-integer any-string]) inner {:max-elements 3})
                             (gen/fmap (fn [[a b]] (->Drawn a b)) (gen/tuple inner inner))]))]
    (gen/frequency (cond-> [[3 edge-values]
                            [3 scalar-values]
                            [2 (gen/scale #(min % 4) (gen/recursive-gen colls leaf))]]
                     ;; a NaN alone, often: it is unequal to itself, so a map that
                     ;; holds one is unequal to a copy of itself
                     nan? (conj [4 (gen/return ##NaN)])))))

(def ^:private any-values (memoize any-value*))

(defn any-value
  "Any value at all, for Any / Any! and the keys an open record does not name
  (the kernel reads them as any CljM.V): the edges, nil, the empty collections,
  the infinities, now and then a NaN when `nan?`, and scalars of every kind,
  small nested vectors, lists, sets, maps and records of them. No fns: a value
  of Any is data. Shrinks toward the edges."
  [nan?]
  (any-values (boolean nan?)))

;; ── Kernel equality & conform-form helpers ──────────────────────────────────────────────

(def kernel-eq-types
  "Kernel scalar types with decidable kernel equality `(== a b)`."
  '#{Nat Int Bool String})

(defn eq-form
  "Kernel equality lambda for scalar kernel type `kty`, for map keys and set
  elements; nil when `kty` has none."
  [kty]
  (when (contains? kernel-eq-types kty)
    (list 'fn ['a :- kty] (list 'fn ['b :- kty] '(== a b)))))

(defn conj-test
  "Conjunction of Clojure test forms `ts`, dropping literal `true`."
  [ts]
  (let [ts (mapcat #(if (and (seq? %) (= 'and (first %))) (rest %) [%]) (remove true? ts))]
    (cond (empty? ts) true
          (next ts) (cons 'and ts)
          :else (first ts))))

(defn every-test
  "`kind` predicate form on `v`, and `inner` over each item named `x` unless `inner` is true."
  [kind x inner v]
  (conj-test [kind (if (true? inner) true (list 'every? (list 'fn [x] inner) v))]))

(defn- conform-every
  "`(clojure.core/every? (fn [e] c) coll)` when `(rec et e)` yields a form `c`, else nil."
  [rec et coll]
  (let [e (gensym "e")]
    (when-let [c (rec et e)]
      (list 'clojure.core/every? (list 'fn [e] c) coll))))

;; ── Base type-representation table ──────────────────────────────────────────────────────

(defn- finite-float?
  "True for finite IEEE floats/doubles; rejects integers, ratios, BigDecimals, NaN and infinities."
  [v]
  (and (float? v) (Double/isFinite v)))

(def ^:private float-codec-spec
  {:enc "CljM.encFloat" :dec "CljM.decFloat" :default 0.0})

(def ^:private any-codec-spec
  {:enc "CljM.encAny"})

(def base-types
  "Single table of writ's built-in base types (matching `writ.kind/base-types`):
   - `:reps`           runtime representation tags
   - `:gen`            test.check generator (`writ.spec.gen`)
   - `:conformer`      runtime predicate (`writ.spec.prop`)
   - `:conformer-form` `(fn [v] form)` Clojure predicate form (`writ.spec.interface`)
   - `:domain-size`    finite cardinality when small
   - `:finite-literals` exact literal values when finite
   - `:kernel-type`    kernel type symbol (nil if unsupported in the kernel route)
   - `:codec`          kernel codec descriptor `{:enc :dec :default}`
   - `:boundary-codec?` true when `boundary/codec` resolves this type directly by name
   - `:key-eq?`        true when usable as a map key / set element in the kernel
   - `:list-element?`  true when `(List T)` / `(Vec T)` uses the direct `List kty` codec
   - `:fn-scalar?`     true when allowed in `(-> A ... B)` fn codecs
   - `:build-base?`    true when every value the conformer takes is in the codec's image, so a
                       `:build` refinement of it is covered whatever its builder makes
   - `:case-kind`      how `laws/cases` expands a binder (`:scalar`, `:float`, `:value`)
   - `:fresh`          fresh kernel binder prefix for `laws/cases`."
  {'Nat     {:reps [:nat]
             :gen gen/nat
             ;; the integers, unbounded: a bignum is one too, as in the prover and the kernel
             :conformer #(and (integer? %) (not (neg? %)))
             :conformer-form (fn [v] (list 'and (list 'integer? v) (list '<= 0 v)))
             :kernel-type 'Nat
             :codec {:enc "CljM.encNat" :dec "CljM.decNat" :default 0}
             :boundary-codec? true :key-eq? true :list-element? true :fn-scalar? true :build-base? true
             :case-kind :scalar :fresh "nat"}
   'Int     {:reps [:int]
             :gen gen/small-integer
             :conformer integer?
             :conformer-form (fn [v] (list 'integer? v))
             :kernel-type 'Int
             :codec {:enc "CljM.encInt" :dec "CljM.decInt" :default 0}
             :boundary-codec? true :key-eq? true :list-element? true :fn-scalar? true :build-base? true
             :case-kind :scalar :fresh "int"}
   'Bool    {:reps [:bool]
             :gen gen/boolean
             :conformer boolean?
             :conformer-form (fn [v] (list 'boolean? v))
             :domain-size 2 :finite-literals [true false]
             :kernel-type 'Bool
             :codec {:enc "CljM.encBool" :dec "CljM.decBool" :default false}
             :boundary-codec? true :key-eq? true :list-element? true :fn-scalar? true :build-base? true
             :case-kind :scalar :fresh "bool"}
   'Char    {:reps [:char]
             :gen gen/char-alpha
             :conformer char?
             :conformer-form (fn [v] (list 'char? v))}
   'String  {:reps [:string]
             :gen any-string
             :conformer string?
             :conformer-form (fn [v] (list 'string? v))
             :kernel-type 'String
             :codec {:enc "CljM.encString" :dec "CljM.decString" :default ""}
             :boundary-codec? true :key-eq? true :list-element? true :fn-scalar? true :build-base? true
             :case-kind :scalar :fresh "string"}
   'Keyword {:reps [:keyword]
             :gen gen/keyword
             :conformer keyword?
             :conformer-form (fn [v] (list 'keyword? v))
             :kernel-type 'String
             :codec {:enc "CljM.encKw" :dec "CljM.decKw" :default ""}
             :key-eq? true :fn-scalar? true
             :case-kind :scalar :fresh "keyword"}
   'Symbol  {:reps [:symbol]
             :gen gen/symbol
             :conformer symbol?
             :conformer-form (fn [v] (list 'symbol? v))
             :kernel-type 'String
             :codec {:enc "CljM.encSym" :dec "CljM.decSym" :default ""}
             :key-eq? true :fn-scalar? true
             :case-kind :scalar :fresh "symbol"}
   'Float   {:reps [:double]
             :gen finite-double
             :conformer finite-float?
             :conformer-form (fn [v] (list 'and (list 'float? v) (list 'Double/isFinite v)))
             :kernel-type 'Float
             :codec float-codec-spec
             :case-kind :float :fresh "d"}
   'Double  {:reps [:double]
             :gen finite-double
             :conformer finite-float?
             :conformer-form (fn [v] (list 'and (list 'float? v) (list 'Double/isFinite v)))
             :kernel-type 'Float
             :codec float-codec-spec
             :case-kind :float :fresh "d"}
   'Float!  {:reps [:double :nan :inf]
             :gen nan-double
             :conformer float?
             :conformer-form (fn [v] (list 'float? v))
             :kernel-type 'Float
             :codec float-codec-spec
             :case-kind :float :fresh "d"}
   'Double! {:reps [:double :nan :inf]
             :gen nan-double
             :conformer float?
             :conformer-form (fn [v] (list 'float? v))
             :kernel-type 'Float
             :codec float-codec-spec
             :case-kind :float :fresh "d"}
   'Unit    {:reps [:nil]
             :gen (gen/return nil)
             :conformer nil?
             :conformer-form (fn [v] (list 'nil? v))
             :domain-size 1}
   ;; Any and Any!: any data value at any depth (no fns); Any! adds NaN.
   ;; Their kernel codec is CljM.encAny over CljM.AnyV (all CljM.V).
   'Any     {:reps [:any]
             :gen (any-value false)
             :conformer (constantly true)
             :conformer-form (constantly true)
             :any? true
             :kernel-type 'CljM.AnyV
             :codec any-codec-spec
             :case-kind :value :fresh "v"}
   'Any!    {:reps [:any :nan]
             :gen (any-value true)
             :conformer (constantly true)
             :conformer-form (constantly true)
             :any? true
             :kernel-type 'CljM.AnyV
             :codec any-codec-spec
             :case-kind :value :fresh "v"}})

;; ── Compound type-representation table ──────────────────────────────────────────────────

(def list-rep-tags
  "Value-codec descriptor tag for each non-nil sequence representation of `(List T)` / `(Vec T)`."
  {:vector :vec :list :plist :seq :lseq})

(defn- coll-conformer
  "Conformer builder for a unary collection whose container satisfies `container?`."
  [container?]
  (fn [c as]
    (let [a? (delay (c (first as)))]
      (fn [v] (and (container? v) (every? @a? v))))))

(defn- tuple-conformer [c as]
  (let [cs (delay (mapv c as))]
    (fn [v] (and (vector? v) (= (count as) (count v))
                 (every? true? (map #(%1 %2) @cs v))))))

(defn- tuple-shape-form [st _ t v]
  (conj-test (concat [(list 'vector? v) (list '= (count (rest t)) (list 'count v))]
                     (map-indexed (fn [i a] (st a (list 'nth v i))) (rest t)))))

(defn- map-conform-form [rec t x]
  (let [ck (conform-every rec (nth t 1) (list 'clojure.core/keys x))
        cv (conform-every rec (nth t 2) (list 'clojure.core/vals x))]
    (when (or ck cv)
      (list 'clojure.core/and (or ck true) (or cv true)))))

(defn- map-shape-form [st x t v]
  (let [kt (st (nth t 1) (list 'key x))
        vt (st (nth t 2) (list 'val x))]
    (every-test (list 'map? v) x (if (and (true? kt) (true? vt)) true (conj-test [kt vt])) v)))

(defn- tuple-conform-form [rec t x]
  (let [cs (keep-indexed (fn [i et] (rec et (list 'clojure.core/nth x i))) (rest t))]
    (when (seq cs) (cons 'clojure.core/and cs))))

(def compound-types
  "Single table of writ's built-in compound type constructors:
   - `:reps`               canonical runtime representations (used by `laws/cases`)
   - `:rep-weights`        `[[rep weight] ...]` for `spec.gen` frequency draws
   - `:record-reps`        record-field representations for `Opt` (`[:absent :nil :some]`)
   - `:record-rep-weights` `[[rep weight] ...]` for `spec.gen/record-gen`
   - `:collection?`        true for size-bounded collections (`List`, `Vec`, `Set`, `Map`)
   - `:conformer`          `(fn [compile-sub args] pred)` for `writ.spec.prop`
   - `:shape-form`         `(fn [sub-shape item-sym t v] form)` for `writ.spec.interface`
   - `:conform-form`       `(fn [sub-conform t x] form-or-nil)` for inner refinements (`laws/conform-form`)
   - `:value-desc`         `(fn [sub-desc keyed-fn index-fn t] desc)` for `laws/value-desc`
   - `:value-desc-error`   `[reason msg]` when refused by `laws/value-desc`
   - `:case-kind`          how `laws/cases` expands a top-level binder."
  {'List  {:reps [:vector :list :seq :nil]
           :rep-weights [[:list 3] [:vector 3] [:seq 2] [:nil 1]]
           :collection? true
           :conformer (coll-conformer #(or (nil? %) (sequential? %)))
           :shape-form (fn [st x t v]
                         (every-test (list 'or (list 'nil? v) (list 'sequential? v)) x (st (second t) x) v))
           :conform-form (fn [rec t x] (conform-every rec (second t) x))
           :value-desc (fn [rec _ _ t] [:list (rec (second t))])
           :case-kind :list-reps}
   'Vec   {:reps [:vector]
           :collection? true
           :conformer (coll-conformer vector?)
           :shape-form (fn [st x t v] (every-test (list 'vector? v) x (st (second t) x) v))
           :conform-form (fn [rec t x] (conform-every rec (second t) x))
           :value-desc (fn [rec _ _ t] [:vec (rec (second t))])
           :case-kind :list-reps}
   'Set   {:reps [:set]
           :collection? true
           :conformer (coll-conformer set?)
           :shape-form (fn [st x t v] (every-test (list 'set? v) x (st (second t) x) v))
           :conform-form (fn [rec t x] (conform-every rec (second t) x))
           :value-desc (fn [rec keyed _ t] [:set (keyed (rec (second t)) t)])
           :case-kind :value}
   'Map   {:reps [:map]
           :collection? true
           :conformer (fn [c as]
                        (let [a? (delay (c (first as)))
                              b? (delay (c (second as)))]
                          (fn [v] (and (map? v) (every? (fn [[k x]] (and (@a? k) (@b? x))) v)))))
           :shape-form map-shape-form
           :conform-form map-conform-form
           :value-desc (fn [rec keyed _ t] [:map (keyed (rec (nth t 1)) t) (rec (nth t 2))])
           :case-kind :value}
   'Index {:reps [:index]
           :conform-form (fn [rec t x] (conform-every rec (nth t 2) (list 'clojure.core/vals x)))
           :value-desc (fn [_ _ index-fn t] (index-fn t))
           :case-kind :value}
   'Opt   {:reps [:nil :some]
           :rep-weights [[:nil 1] [:some 3]]
           :record-reps [:absent :nil :some]
           :record-rep-weights [[:absent 1] [:nil 1] [:some 3]]
           :conformer (fn [c as]
                        (let [a? (delay (c (first as)))]
                          (fn [v] (or (nil? v) (@a? v)))))
           :shape-form (fn [st _ t v]
                         (let [inner (st (second t) v)]
                           (if (true? inner) true (list 'or (list 'nil? v) inner))))
           :conform-form (fn [rec t x]
                           (when-let [c (rec (second t) x)]
                             (list 'clojure.core/or (list 'clojure.core/nil? x) c)))
           :value-desc (fn [rec _ _ t] [:opt (rec (second t))])
           :case-kind :opt}
   'Or    {:reps [:choice]
           :conformer (fn [c as]
                        (let [cs (delay (mapv c as))]
                          (fn [v] (boolean (some #(% v) @cs)))))
           :shape-form (fn [st _ t v]
                         (let [ts (map #(st % v) (rest t))]
                           (if (some true? ts) true (cons 'or ts))))
           :case-kind :choice}
   'Tuple {:reps [:vector]
           :conformer tuple-conformer
           :shape-form tuple-shape-form
           :conform-form tuple-conform-form
           :value-desc (fn [rec _ _ t] (into [:tuple] (map rec (rest t))))
           :case-kind :tuple}
   '&     {:reps [:vector]
           :conformer tuple-conformer
           :shape-form tuple-shape-form}
   '->    {:reps [:fn]
           :conformer (fn [_ _] ifn?)
           :value-desc-error [:out-of-scope "a forall over fns"]
           :case-kind :fn}})

;; ── Query helpers ───────────────────────────────────────────────────────────────────────

(defn base-entry
  "Table entry for built-in base type symbol `t`, or nil."
  [t]
  (get base-types t))

(defn compound-entry
  "Table entry for built-in compound type constructor symbol `head`, or nil."
  [head]
  (get compound-types head))

(defn base-gen
  "test.check generator for built-in base type `t`, or nil."
  [t]
  (:gen (get base-types t)))

(defn base-conformer
  "Runtime conformer predicate for built-in base type `t`, or nil."
  [t]
  (:conformer (get base-types t)))

(defn conformer-form
  "Clojure predicate form checking that value form `v` fits built-in base type `t`, or nil."
  [t v]
  (when-let [f (:conformer-form (get base-types t))]
    (f v)))

(defn compound-conformer
  "Conformer builder `(fn [compile-sub args] pred)` for compound head `h`, or nil."
  [h]
  (:conformer (get compound-types h)))

(defn shape-form
  "Shape-test builder `(fn [sub-shape item-sym t v] form)` for compound head `h`, or nil."
  [h]
  (:shape-form (get compound-types h)))

(defn domain-size
  "Finite cardinality of base type `t`, or nil."
  [t]
  (:domain-size (get base-types t)))

(defn finite-literals
  "Vector of exact literal values of base type `t` when finite, or nil."
  [t]
  (:finite-literals (get base-types t)))

(defn any-type?
  "True when `t` is `Any` or `Any!`."
  [t]
  (boolean (:any? (get base-types t))))

(defn collection-head?
  "True when compound head `h` is a size-bounded collection (`List`, `Vec`, `Set`, `Map`)."
  [h]
  (boolean (:collection? (get compound-types h))))

(defn representations
  "Canonical runtime representations vector for base or compound type `t`, or nil."
  [t]
  (:reps (or (get base-types t) (get compound-types t))))

(defn rep-weights
  "`[[rep weight] ...]` frequency table for compound type `head`, or nil."
  [head]
  (:rep-weights (get compound-types head)))

(defn record-opt-reps
  "Canonical representations for an `(Opt T)` field in a record."
  []
  (:record-reps (get compound-types 'Opt)))

(defn record-opt-rep-weights
  "`[[rep weight] ...]` frequency table for an `(Opt T)` field in a record."
  []
  (:record-rep-weights (get compound-types 'Opt)))

(defn list-rep-tag
  "Value-codec descriptor tag for non-nil list representation `rep` (`:vector`, `:list`, `:seq`)."
  [rep]
  (get list-rep-tags rep))

(defn kernel-type-of
  "Kernel type symbol for base type `t`, or nil."
  [t]
  (:kernel-type (get base-types t)))

(defn codec-of
  "Kernel codec descriptor `{:enc :dec :default}` for base type `t`, or nil."
  [t]
  (:codec (get base-types t)))

(defn direct-codec
  "Kernel codec descriptor for a core Lean DSL scalar type (`Nat`, `Int`, `Bool`, `String`),
  used directly by `writ.lean.clj-model.boundary/codec`; nil for all other types."
  [t]
  (let [e (get base-types t)]
    (when (:boundary-codec? e) (:codec e))))

(defn fn-scalar?
  "True when base type `t` is a scalar allowed in kernel fn codecs."
  [t]
  (boolean (:fn-scalar? (get base-types t))))

(defn build-base?
  "True when base type `t` can be the base of a `:build` refinement in the kernel route."
  [t]
  (boolean (:build-base? (get base-types t))))

(defn float-type?
  "True when `t` is Float, Double, Float! or Double!."
  [t]
  (= :float (:case-kind (get base-types t))))

(defn host-scalar
  "[kernel-type codec] of base type `t` in the signature of an assumed host member, or nil: a
  scalar's own, and for a float type `CljM.Num` (integers and doubles), because assumed host
  members are not wrapped at runtime and may return integers unchecked (e.g. `Math/round`)."
  [t]
  (cond (float-type? t) ['CljM.Num {:enc "CljM.encNum" :dec "CljM.decNum" :default '(CljM.Num.nflt 0.0)}]
        (fn-scalar? t) [(kernel-type-of t) (codec-of t)]))

(defn list-element?
  "True when base type `t` uses the direct `List kty` kernel codec."
  [t]
  (boolean (:list-element? (get base-types t))))

(defn scalar-value-desc
  "Value descriptor `[:scalar kty enc eq-form-or-nil]` for base type `t`, or nil."
  [t]
  (when-let [{:keys [kernel-type codec key-eq?]} (get base-types t)]
    (when kernel-type
      [:scalar kernel-type (:enc codec) (when key-eq? (eq-form kernel-type))])))

(defn mentions?
  "True when type form `t` mentions type name `nm` anywhere inside it."
  [t nm]
  (boolean (some #{nm} (tree-seq #(or (seq? %) (map? %) (vector? %))
                                 #(if (map? %) (vals %) (seq %))
                                 (if (or (seq? t) (map? t) (vector? t)) t (list t))))))
