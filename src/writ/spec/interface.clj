(ns writ.spec.interface
  "A behaviour spec's interface: the shapes its `:out` gives its
  outcomes, as tests a law can state, and the shapes writ infers for the
  values a step passes on, where `:out` leaves one out.

  A shape is a writ type.  `shape-test` turns one into a predicate form
  of a value, made of clojure.core fns the kernel route models, so a law
  that a value has it may be proved and kernel-checked; a part it cannot
  state that way (a data type, a refinement) is tested through
  `conforms-in?`, at the spec's types.

  `type-of` infers the shape of a form of the code, given the types of
  the names it reads: a literal's, a map literal's keys, a key read from
  a map of known shape, an item of a Tuple by `nth`, arithmetic and
  predicates, `assoc`, `if`.  Any
  other form is Any.  `join` is the shape both of two values have."
  (:require [writ.kind :as kind]
            [writ.spec.prop :as prop]
            [writ.spec.surface :refer [registry]]))

;; --- shapes as tests ---------------------------------------------------------------

(def ^:private base-tests
  "The test of a value of each base type, as a fn of the value's form."
  {'Int (fn [v] (list 'integer? v))
   'Nat (fn [v] (list 'and (list 'integer? v) (list '<= 0 v)))
   'String (fn [v] (list 'string? v))
   'Keyword (fn [v] (list 'keyword? v))
   'Symbol (fn [v] (list 'symbol? v))
   'Bool (fn [v] (list 'boolean? v))
   'Char (fn [v] (list 'char? v))
   'Unit (fn [v] (list 'nil? v))
   'Float (fn [v] (list 'number? v))
   'Double (fn [v] (list 'number? v))
   'Float! (fn [v] (list 'number? v))
   'Double! (fn [v] (list 'number? v))})

(defn any?*
  "Does shape t hold of every value: Any, or nothing said?"
  [t]
  (or (nil? t) (contains? '#{Any Any!} (prop/plain t))))

(defn- conj-test
  "The conjunction of tests ts, true dropped."
  [ts]
  (let [ts (mapcat #(if (and (seq? %) (= 'and (first %))) (rest %) [%]) (remove true? ts))]
    (cond (empty? ts) true (next ts) (cons 'and ts) :else (first ts))))

(declare shape-test)

(defn- map-shape-test
  "The test that value form v has map shape t: each key present with its
  shape, an Opt key absent or nil or of its shape."
  [st t v]
  (conj-test (cons (list 'map? v)
                   (for [[k kt] (sort-by (comp str key) t)
                         :let [g (list 'get v k)]]
                     (if (prop/opt-type? kt)
                       (let [inner (st (second kt) g)]
                         (if (true? inner) true (list 'or (list 'nil? g) inner)))
                       (conj-test [(list 'contains? v k) (st kt g)]))))))

(defn- every-test
  "kind? of v, and inner of each item, named x, unless inner is true."
  [kind x inner v]
  (conj-test [kind (if (true? inner) true (list 'every? (list 'fn [x] inner) v))]))

(defn- form-shape-test
  "The test that value form v has shape t, a form (Opt a), (Vec a),
  (Set a), (List a), (Map k a), (Tuple ...) or (Or ...); nil for any
  other.  st tests a part, x names an item."
  [st x t v]
  (let [[h a b] t]
    (case h
      Opt (let [inner (st a v)] (if (true? inner) true (list 'or (list 'nil? v) inner)))
      Vec (every-test (list 'vector? v) x (st a x) v)
      Set (every-test (list 'set? v) x (st a x) v)
      List (every-test (list 'or (list 'nil? v) (list 'sequential? v)) x (st a x) v)
      Map (let [kt (st a (list 'key x)) vt (st b (list 'val x))]
            (every-test (list 'map? v) x (if (and (true? kt) (true? vt)) true (conj-test [kt vt])) v))
      (Tuple &) (conj-test (concat [(list 'vector? v) (list '= (count (rest t)) (list 'count v))]
                                   (map-indexed (fn [i a] (st a (list 'nth v i))) (rest t))))
      ;; a choice read once: a form v (a record's field, `(get s k)`) is bound to x and each
      ;; part tests x, so a proof meets the read once and not once per part (writ-c7d.172)
      Or (if (symbol? v)
           (let [ts (map #(st % v) (rest t))] (if (some true? ts) true (cons 'or ts)))
           (let [ts (map #(st % x) (rest t))] (if (some true? ts) true (list 'let [x v] (cons 'or ts)))))
      nil)))

(def ^:private max-alias-depth
  "How deep shape-test reads refinements that are aliases before it leaves
  the rest to conforms-in?: a type that names itself stops there."
  8)

(defn- alias-base
  "The base of refinement t of spec spec-ns when t is an alias, a
  refinement with no predicate and no builder of its own: a value is of t
  exactly when it is of its base, as prop/conforms? reads it.  nil else."
  [spec-ns t]
  (when (symbol? t)
    (let [r (some #(when (= (symbol (name t)) (:name %)) %) (:refines (get @registry spec-ns)))]
      (when (and r (true? (:pred r)) (not (contains? r :build)))
        (:base r)))))

(defn- closed-base
  "The record of refinement t of spec spec-ns when t closes it, `(refine
  T (Closed {...}))` with no other predicate and no builder: a value is of
  t exactly when it has the record's shape and no keys but its own.  nil
  else."
  [spec-ns t]
  (when (symbol? t)
    (let [r (some #(when (= (symbol (name t)) (:name %)) %) (:refines (get @registry spec-ns)))
          b (:base r)]
      (when (and r (map? b) (not (contains? r :build))
                 (= (:pred r) (list 'writ.spec/closed? (:var r) (set (keys b)))))
        b))))

(defn- refined
  "Refinement t of spec spec-ns when its predicate is a form over its var and it has no
  builder, `(refine T [x base] pred)`: a value is of t exactly when it has its base's
  shape and the predicate holds of it.  [var base pred], else nil."
  [spec-ns t]
  (when (symbol? t)
    (let [r (some #(when (= (symbol (name t)) (:name %)) %) (:refines (get @registry spec-ns)))]
      (when (and r (symbol? (:var r)) (not (contains? r :build)) (some? (:base r))
                 (or (seq? (:pred r)) (true? (:pred r))))
        [(:var r) (:base r) (:pred r)]))))

(defn- closed-test
  "The test that map form v has no keys but those of record b."
  [b x v]
  (list 'every? (list 'fn [[x '_]] (list 'contains? (set (keys b)) x)) v))

(defn shape-test
  "The test that the value form v has shape t, of spec spec-ns: true for
  Any; base types, map shapes, Opt, Vec, List, Set, Map, Tuple, Or and
  literal types by clojure.core's predicates, a refinement that is an
  alias of one of these as its base is, and one that closes a record (its
  shape, and no keys but its own); anything else by conforms-in?, at the
  spec's types."
  ([spec-ns t v] (shape-test spec-ns t v 1))
  ([spec-ns t v depth]
   (let [t (prop/plain t)
         st #(shape-test spec-ns %1 %2 (inc depth))
         base (when (<= depth max-alias-depth) (alias-base spec-ns t))
         closed (when (<= depth max-alias-depth) (closed-base spec-ns t))
         [x rb pred] (when (<= depth max-alias-depth) (refined spec-ns t))]
     (or (cond
           (any?* t) true
           ;; a refinement is read before a name of writ's, as conforms? reads it
           base (shape-test spec-ns base v (inc depth))
           closed (conj-test [(map-shape-test st closed v) (closed-test closed (symbol (str "k__" depth)) v)])
           ;; its base's shape, then its predicate, read only of a value of that shape
           rb (let [bt (shape-test spec-ns rb v (inc depth))]
                (if (true? pred) bt (conj-test [bt (list 'let [x v] pred)])))
           (and (symbol? t) (contains? base-tests t)) ((get base-tests t) v)
           (kind/literal-type? t) (list '= t v)
           (map? t) (map-shape-test st t v)
           (and (seq? t) (symbol? (first t))) (form-shape-test st (symbol (str "x__" depth)) t v))
         (list `conforms-in? (list 'quote spec-ns) (list 'quote t) v)))))

(def ^:private tenvs (atom {}))

(defn conforms-in?
  "In a law: is v of type t, read at spec spec-ns's types?"
  [spec-ns t v]
  (let [tenv (or (get @tenvs spec-ns)
                 ;; writ.spec.fit reads the plan, which reads this: resolved when a law runs
                 (let [te ((requiring-resolve 'writ.spec.fit/type-env-of) (get @registry spec-ns) spec-ns)]
                   (swap! tenvs assoc spec-ns te)
                   te))]
    (prop/conforms? t v tenv)))

;; --- shapes inferred from the code ---------------------------------------------------

(def ^:dynamic *may*
  "When true, `join` of two maps keeps the keys either has: the keys a
  value may have, not the ones it must (writ.spec.behaviour's data
  chain)."
  false)

(defn join
  "The shape values of shape a and of shape b both have: the one shape
  when they are the same, a map of the keys both have for two maps (of
  the keys either has, under *may*), and Any otherwise.  nil is no value
  yet."
  [a b]
  (cond (nil? a) b
        (nil? b) a
        (= a b) a
        (and (map? a) (map? b))
        (if *may*
          (merge-with join a b)
          (into {} (for [k (keys a) :when (contains? b k)] [k (join (get a k) (get b k))])))
        (and (contains? '#{Int Nat} a) (contains? '#{Int Nat} b)) 'Int
        :else 'Any))

(defn- literal-shape [f]
  (cond (string? f) 'String
        (keyword? f) 'Keyword
        (integer? f) 'Int
        (boolean? f) 'Bool
        (nil? f) 'Unit))

(def ^:private int-ops '#{inc dec + - * quot rem mod count max min abs})
(def ^:private bool-ops '#{= not= < > <= >= not zero? pos? neg? even? odd? nil? some? empty?
                           contains? string? int? map? vector? keyword? boolean? number?})

(defn- head [f] (when (and (seq? f) (symbol? (first f))) (symbol (name (first f)))))

(defn- seq-conversion
  "The name a destructured map parameter's conversion of a seq reads, or
  nil: (if (seq? p) <seq as map> p)."
  [f]
  (when (and (= 'if (head f)) (= 4 (count f)) (symbol? (nth f 3))
             (= 'seq? (head (second f))) (= (nth f 3) (second (second f))))
    (nth f 3)))

(defn- item-of
  "The shape of item i of a value of shape t, a Tuple; Any otherwise."
  [t i]
  (let [t (prop/plain t)]
    (if (and (seq? t) (= 'Tuple (first t)) (< -1 i (count (rest t))))
      (nth (rest t) i)
      'Any)))

(defn- key-of
  "The shape of key k of a value of shape t."
  [t k]
  (if (map? t)
    (let [kt (get t k 'Any)] (if (prop/opt-type? kt) 'Any kt))
    'Any))

(declare type-of)

(defn- update-type
  "The shape of (update m :k g args..), m's with :k's what g makes of the value
  there; Any where it cannot tell."
  [f env]
  (let [m (when (<= 4 (count f)) (type-of (second f) env))]
    (if (and (map? m) (keyword? (nth f 2)) (symbol? (nth f 3)))
      (let [x (gensym "x__update")]
        (assoc m (nth f 2) (type-of (list* (nth f 3) x (drop 4 f)) (assoc env x (key-of m (nth f 2))))))
      'Any)))

(defn- call-type
  "The shape of call form f, headed h, the names in env having their
  shapes; Any where it cannot tell."
  [h f env]
  (let [ty #(type-of % env)]
    (cond
      (and (= 'get h) (= 3 (count f)) (keyword? (nth f 2))) (key-of (ty (second f)) (nth f 2))
      (and (= 'nth h) (<= 3 (count f) 4) (int? (nth f 2))) (item-of (ty (second f)) (nth f 2))
      (and (= 'assoc h) (even? (count f)) (map? (ty (second f))) (every? keyword? (take-nth 2 (drop 2 f))))
      (into (ty (second f)) (for [[k x] (partition 2 (drop 2 f))] [k (ty x)]))
      (= 'update h) (update-type f env)
      (and (= 'if h) (<= 3 (count f) 4)) (join (ty (nth f 2)) (if (= 4 (count f)) (ty (nth f 3)) 'Unit))
      (contains? int-ops h) (if (every? #(contains? '#{Int Nat} (ty %)) (rest f)) 'Int 'Any)
      (contains? bool-ops h) 'Bool
      (= 'str h) 'String
      :else 'Any)))

(defn type-of
  "The shape of the closed form f of the code, the names in env having
  their shapes; Any where it cannot tell."
  [f env]
  (let [ty #(type-of % env)]
    (cond
      (symbol? f) (get env f 'Any)
      (literal-shape f) (literal-shape f)
      (and (map? f) (every? keyword? (keys f))) (into {} (for [[k x] f] [k (ty x)]))
      (seq-conversion f) (ty (seq-conversion f))
      (not (seq? f)) 'Any
      (keyword? (first f)) (if (<= 2 (count f) 3) (key-of (ty (second f)) (first f)) 'Any)
      :else (call-type (head f) f env))))

(defn shown-any?
  "Is any part of shape t Any: does it fall short of saying what the
  value is?"
  [t]
  (boolean (some #(contains? '#{Any Any!} %) (tree-seq coll? #(if (map? %) (vals %) (seq %)) (prop/plain t)))))
