(ns writ.spec.prop
  "Laws as propositions, and types at runtime: a law desugared, the bounds
  its quantifiers prove, and the conformers that say whether a value is of
  a type."
  (:refer-clojure :exclude [indexed?])
  (:require [clojure.walk :as walk]
            [writ.data :as dt]
            [writ.kind :as kind]
            [writ.law :as lw]
            [writ.norm :as norm]
            [writ.spec.surface :refer [fail! parse-binders simple-sym?]]))

;; --- propositions ----------------------------------------------------------

(defn head? [f s]
  (and (seq? f) (symbol? (first f)) (= s (name (first f)))))

(defn quant? [p] (or (head? p "forall") (head? p "exists")))

(defn desugar
  "Multi-binder quantifiers, (forall [x A, y B] P), into nested ones, the
  single-binder shape writ.law reads; an implication inside an expression
  into the if it means there."
  [p]
  (cond
    (quant? p)
    (let [[q bs body & more] p]
      (when-let [[x] (and (vector? bs) (first (filter (comp nil? second) (parse-binders bs))))]
        (fail! "give `" x "` a type: it is passed to no signed fn of the target, so writ "
               "cannot tell what it ranges over"))
      (when-not (and (vector? bs) (seq bs) (even? (count bs))
                     (every? simple-sym? (take-nth 2 bs)) (some? body) (empty? more))
        (fail! "`" (name q) "` must be (" (name q) " [x T ...] P), had: " (pr-str p)))
      (reduce (fn [acc [x t]] (list (symbol (name q)) [x t] acc))
              (desugar body)
              (reverse (partition 2 bs))))
    (or (head? p "and") (head? p "=>"))
    (cons (first p) (map desugar (rest p)))
    ;; (let [bs] (=> P Q)) is (=> (let [bs] P) (let [bs] Q)): a law may name
    ;; what its hypothesis and its conclusion both read
    (and (seq? p) (contains? '#{let clojure.core/let} (first p)) (= 3 (count p))
         (vector? (second p)) (head? (desugar (nth p 2)) "=>"))
    (let [[_ bs inner] p
          [_ h c] (desugar inner)]
      (list '=> (list 'let bs h) (list 'let bs c)))
    ;; an implication inside an expression, (every? (fn [k] (=> P Q)) ks),
    ;; is no hypothesis of the law: there it is a value, true where P is not
    :else (walk/prewalk (fn [f] (if (and (head? f "=>") (= 3 (count f)))
                                  (list 'if (nth f 1) (nth f 2) true)
                                  f))
                        p)))

;; --- an integer between bounds ----------------------------------------------------

(def ^:private binding-heads
  '#{let let* fn fn* loop loop* for doseq letfn binding when-let if-let when-some if-some
     as-> cond-> cond->> some-> some->> case condp})

(defn- inline-helpers
  "form with each call of a spec helper -- a defn of one expression that
  binds no names of its own -- replaced by its body at the call's
  arguments, to depth 4.  helpers: name -> [params body]."
  [form helpers]
  (let [plain? (fn [[_ body]] (not-any? #(and (seq? %) (contains? binding-heads (first %)))
                                        (tree-seq coll? seq body)))
        helpers (into {} (filter (comp plain? val)) helpers)]
    (letfn [(inl [f depth]
              (cond
                (and (seq? f) (contains? helpers (first f)) (pos? depth)
                     (= (count (first (get helpers (first f)))) (count (rest f))))
                (let [[params body] (get helpers (first f))]
                  (inl (walk/postwalk-replace (zipmap params (map #(inl % depth) (rest f))) body)
                       (dec depth)))
                (seq? f) (apply list (map #(inl % depth) f))
                (vector? f) (mapv #(inl % depth) f)
                :else f))]
      (inl form 4))))

(defn- mentions-term?
  "Does t appear anywhere in form f?"
  [t f]
  (some #{t} (tree-seq coll? seq f)))

(defn- bound-pair
  "The bounds one comparison (op l r) of < or <= puts on t, nil when t
  appears some other way."
  [t op l r]
  (let [k (if (= '< op) 1 0)]
    (cond
      (not (or (mentions-term? t l) (mentions-term? t r))) [[:fact (list op l r)]]
      (and (= t l) (not (mentions-term? t r))) [[:up r k]]
      (and (= t r) (not (mentions-term? t l))) [[:lo l k]])))

(defn- equal-bounds
  "The bounds (= l r) puts on t: both of them at the other side."
  [t xs]
  (when (= 2 (count xs))
    (let [[l r] xs]
      (cond (and (= t l) (not (mentions-term? t r))) [[:lo r 0] [:up r 0]]
            (and (= t r) (not (mentions-term? t l))) [[:lo l 0] [:up l 0]]))))

(defn- bounds-of
  "An atom of an integer t's range as a vector of [:lo L k] (L + k <= t),
  [:up U k] (t + k <= U) and [:fact f] (a part without t); nil when t
  appears some other way."
  [a t]
  (cond
    (not (mentions-term? t a)) [[:fact a]]
    (not (and (seq? a) (symbol? (first a)))) nil
    :else
    (let [op (symbol (name (first a))), xs (vec (rest a))]
      (case op
        (< <=) (when (>= (count xs) 2)
                 (let [ps (map #(bound-pair t op %1 %2) xs (rest xs))]
                   (when (every? some? ps) (vec (apply concat ps)))))
        (> >=) (bounds-of (apply list (if (= '> op) '< '<=) (rseq xs)) t)
        = (equal-bounds t xs)
        nil))))

(defn- bounds->formula
  "The facts of parts, and each lower bound at most each upper one, as
  one formula; a Nat's t is at least 0."
  [parts tn]
  (let [xs (apply concat parts)
        facts (keep #(when (= :fact (first %)) (second %)) xs)
        los (cond-> (filter #(= :lo (first %)) xs) (= 'Nat tn) (conj [:lo 0 0]))
        ups (filter #(= :up (first %)) xs)
        meets (for [[_ l k1] los, [_ u k2] ups
                    :let [k (+ k1 k2)]]
                (list '<= (if (zero? k) l (list '+ l k)) u))
        cs (distinct (concat facts meets))]
    (case (count cs) 0 true 1 (first cs) (cons 'and cs))))

(defn- and-parts
  "The conjuncts of f, nested ands flattened."
  [f]
  (if (head? f "and") (mapcat and-parts (rest f)) [f]))

(defn eliminate-exists
  "Each (exists [t Nat] P), or over Int, whose body -- its spec helpers
  inlined -- is a conjunction of bounds on t and facts without t, read as
  the facts and each lower bound at most each upper one: over the
  integers there is such a t exactly then.  The prover reads that, and a
  test evaluates it exactly, where sampling t could miss the one value.
  An exists of any other shape is left as it is."
  [p helpers]
  (cond
    (head? p "exists")
    (let [[q [t ty] body] p
          body (eliminate-exists body helpers)
          tn (when (symbol? ty) (symbol (name ty)))
          parts (when (contains? '#{Nat Int} tn)
                  (map #(bounds-of % t) (and-parts (inline-helpers body helpers))))]
      (if (or (nil? parts) (some nil? parts))
        (list q [t ty] body)
        (bounds->formula parts tn)))
    (head? p "forall") (let [[q b body] p] (list q b (eliminate-exists body helpers)))
    (or (head? p "and") (head? p "=>")) (cons (first p) (map #(eliminate-exists % helpers) (rest p)))
    :else p))

(defn- auto-proof
  "The proof term a law's shape dictates, for writ.law/prove: refl for an
  equality, pair for a conjunction, fn for a universal or implication (a
  conclusion equal to its hypothesis cites it).  nil when the shape has no
  static proof (a predicate, an existential)."
  [p]
  (cond
    (head? p "=") 'refl
    (head? p "and") (let [ts (map auto-proof (rest p))]
                      (when (every? some? ts) (cons 'pair ts)))
    (head? p "=>") (let [h (gensym "h")]
                     (if (= (nth p 1) (nth p 2))
                       (list 'fn [h] h)
                       (when-let [t (auto-proof (nth p 2))] (list 'fn [h] t))))
    (head? p "forall") (let [[_ [x _] body] p]
                         (when-let [t (auto-proof body)] (list 'fn [x] t)))
    :else nil))

(defn try-prove
  "true when writ.norm discharges `p` statically."
  [p tenv opaque numeric-fns]
  (when-let [t (auto-proof p)]
    (try
      (binding [norm/*opaque* opaque
                norm/*numeric-fns* numeric-fns]
        (lw/prove p t {:laws {} :hyps {} :numeric #{} :tenv tenv}))
      true
      (catch Throwable _ false))))

;; --- types at runtime --------------------------------------------------------

(defn plain [t]
  (cond (symbol? t) (symbol (name t))
        (seq? t) (apply list (map plain t))
        (map? t) (update-vals t plain)
        :else t))

(defn opt-type? [t] (and (seq? t) (= 'Opt (first t))))

(defn- subst [t m]
  (cond (symbol? t) (get m t t)
        (seq? t) (apply list (map #(subst % m) t))
        :else t))

(defn ctor-info
  "[ctor-sym {:fields [types]}] for a data value's constructor, with the
  type's parameters instantiated at `args`."
  [decl args c]
  (when-let [info (get (:ctors decl) c)]
    (let [m (zipmap (:params decl) args)]
      {:fields (mapv #(subst % m) (:fields info))})))

(defn data-decl [t tenv]
  (let [h (if (seq? t) (first t) t)]
    (when-let [d (get tenv h)]
      (when-not (:tvar d) [d (if (seq? t) (vec (rest t)) [])]))))

(declare conforms?)

(defn- conforms-data?
  "A data value is a vector headed by its constructor keyword, one element
  per field: [:Leaf], [:Node l v r]."
  [d args v tenv]
  (let [info (when (and (vector? v) (keyword? (first v)))
               (ctor-info d args (symbol (name (first v)))))]
    (boolean
      (and info
           (= (count (:fields info)) (dec (count v)))
           (every? true? (map #(conforms? %1 %2 tenv) (:fields info) (rest v)))))))

(defn unique-by?
  "Do no two of xs share (f x)?  True of none or one."
  [f xs]
  (let [ks (map f xs)] (= (count ks) (count (distinct ks)))))

(defn indexed?
  "Is db a map of records, each kept under its field k, no two sharing a
  field named in unique?  What an (Index :k R :unique [...]) says beyond
  its records' own type; a refinement of an Index checks it in its
  predicate, so a step that lands in one must keep it."
  [k unique db]
  (and (map? db)
       (every? (fn [[i x]] (= i (get x k))) db)
       (every? #(unique-by? % (vals db)) unique)))

(defn closed?
  "Has map v no keys but those of set ks?  What a refinement of a
  (Closed {...}) record says beyond the record: a record type is open,
  keys it does not name may be there; a closed one has only its own."
  [v ks]
  (and (map? v) (every? #(contains? ks %) (keys v))))

(defn refine-pred
  "[base pred] of a refinement of base (as written) over variable v whose
  own predicate is pred: a (Closed {...}) base is its record, and pred
  then says it has no other keys; a refinement of an Index says its
  records are kept under their key."
  [v base pred]
  (let [closed (when (and (seq? base) (= 'Closed (first base)) (map? (second base))) (second base))
        base (or closed base)
        own (cond closed (list 'writ.spec/closed? v (set (keys closed)))
                  (and (kind/index-type? base) (keyword? (second base)))
                  (let [{k :key u :unique} (kind/index-parts base)]
                    (list 'writ.spec/indexed? k u v)))]
    [base (cond (nil? own) pred
                (true? pred) own
                :else (list 'and own pred))]))

(defn refinement [t tenv]
  (when (symbol? t) (get-in tenv [:writ.spec/refines (symbol (name t))])))

(def ^:private conformers
  "Each type's compiled check, by type, for the few type environments
  seen last, each found by identity: a check runs the code thousands of
  times, every value through the same few types."
  (atom []))

(declare conformer)

(defn- named-conformer
  "The check of a type named by symbol t: a built-in, a data type, or
  anything else passing."
  [t tenv]
  (case t
    ;; the integers, unbounded: a bignum is one too, as in the prover and the kernel
    Nat #(and (integer? %) (not (neg? %)))
    Int integer?
    Bool boolean?
    String string?
    Char char?
    Keyword keyword?
    Symbol symbol?
    (Float Double Float! Double!) number?
    Unit nil?
    (Any Any!) (constantly true)
    (if-let [[d args] (data-decl t tenv)]
      (fn [v] (conforms-data? d args v tenv))
      (constantly true))))

(defn- index-conformer
  "The check of an index type t: a map of records of its record type,
  each kept under its key, no two sharing a unique field."
  [t c]
  (let [{k :key r :of u :unique} (kind/index-parts t)
        r? (c r)]
    (fn [v] (and (map? v)
                 (every? (fn [[i x]] (and (r? x) (= i (get x k)))) v)
                 (every? #(unique-by? % (vals v)) u)))))

(defn- compound-conformer
  "The check of a type applied to arguments, (h a ...); c compiles a
  type's check."
  [t tenv c]
  (let [[h & as] t
        a? (delay (c (first as)))]
    (case h
      Opt (fn [v] (or (nil? v) (@a? v)))
      ;; a value of any one of the types
      Or (let [cs (delay (mapv c as))] (fn [v] (boolean (some #(% v) @cs))))
      List (fn [v] (and (or (nil? v) (sequential? v)) (every? @a? v)))
      Vec (fn [v] (and (vector? v) (every? @a? v)))
      Set (fn [v] (and (set? v) (every? @a? v)))
      Map (let [b? (delay (c (second as)))]
            (fn [v] (and (map? v) (every? (fn [[k x]] (and (@a? k) (@b? x))) v))))
      (Tuple &) (let [cs (delay (mapv c as))]
                  (fn [v] (and (vector? v) (= (count as) (count v))
                               (every? true? (map #(%1 %2) @cs v)))))
      -> ifn?
      (if-let [[d args] (data-decl t tenv)]
        (fn [v] (conforms-data? d args v tenv))
        (constantly true)))))

(defn- conformer*
  "Type t compiled to a predicate on values under tenv: what conforms?
  says of a value, the type read once."
  [t tenv]
  (let [t (plain t)
        c #(conformer % tenv)]
    (cond
      (refinement t tenv)
      (let [{:keys [base pred]} (refinement t tenv)
            base? (c base)]
        (fn [v] (boolean (and (base? v) (pred v)))))

      (symbol? t) (named-conformer t tenv)

      ;; a literal type holds its one value
      (kind/literal-type? t) (fn [v] (= t v))

      ;; a record: each key of its own type; an (Opt T) key may be absent,
      ;; and keys it does not name may be there too
      (map? t)
      (let [ks (mapv (fn [[k kt]] [k (c kt) (opt-type? kt)]) t)]
        (fn [v] (and (map? v)
                     (every? (fn [[k ok? opt]] (if (contains? v k) (ok? (get v k)) opt)) ks))))

      (and (kind/index-type? t) (not (data-decl t tenv))) (index-conformer t c)
      (seq? t) (compound-conformer t tenv c)
      :else (constantly true))))

(def ^:private max-remembered
  "How many collections one type's check remembers having passed."
  4096)

(defn- remembering
  "Check f, remembering by identity the collections it passed.  A value
  is immutable, so one that fit once fits again: a recursive fn handed
  the parts of a value checked whole -- the subtrees of a tree, the rest
  of a list -- would otherwise check each part again at every call, the
  whole walk over at every level.  The parts are remembered as the
  check of the whole reaches them, through the same compiled checks."
  [f]
  (let [seen (atom {:n 0 :by {}})]
    (fn [v]
      (if-not (coll? v)
        (f v)
        (let [h (System/identityHashCode v)]
          (or (boolean (some #(identical? % v) (get-in @seen [:by h])))
              (let [r (f v)]
                (when r
                  (swap! seen (fn [s] (if (>= (:n s) max-remembered)
                                        {:n 1 :by {h [v]}}
                                        (-> s (update :n inc) (update-in [:by h] (fnil conj []) v))))))
                r)))))))

(defn conformer
  "Type t's compiled check under tenv, compiled once."
  [t tenv]
  (let [cs @conformers
        [_ m] (or (some #(when (identical? tenv (first %)) %) cs)
                  (let [e [tenv (atom {})]]
                    (swap! conformers #(conj (if (< (count %) 8) % (subvec % 1)) e))
                    e))]
    (or (get @m t)
        (let [f (remembering (conformer* t tenv))]
          (swap! m assoc t f)
          f))))

(defn conforms?
  "Does value `v` fit type `t`?  Unknown types and type variables pass."
  [t v tenv]
  ((conformer t tenv) v))

(defn ctor-refines
  "The constructors of a data form of no parameters that are states, as
  writ.spec/data registers them: [name pred] each, but for the names in
  own, which the spec refines itself."
  [f own]
  (let [{:keys [name params ctors]} (dt/parse f)]
    (for [c (sort (keys ctors))
          :when (and (empty? params) (not= c name) (not (contains? own c))
                     (not (contains? kind/base-types c))
                     (not (contains? kind/builtin-ctors (clojure.core/name c))))]
      [c (list '= (keyword c) '(first x))])))
