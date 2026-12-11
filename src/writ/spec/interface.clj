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
  a map of known shape, arithmetic and predicates, `assoc`, `if`.  Any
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

(defn shape-test
  "The test that the value form v has shape t, of spec spec-ns: true for
  Any; base types, map shapes, Opt, Vec, List, Set, Map, Tuple, Or and
  literal types by clojure.core's predicates; anything else by
  conforms-in?, at the spec's types."
  ([spec-ns t v] (shape-test spec-ns t v 1))
  ([spec-ns t v depth]
  (let [t (prop/plain t)
        st #(shape-test spec-ns %1 %2 (inc depth))
        fresh #(symbol (str "x__" depth))
        each (fn [kind? a] (let [x (fresh) inner (st a x)]
                             (conj-test [(list kind? v)
                                         (when-not (true? inner) (list 'every? (list 'fn [x] inner) v))])))]
    (cond
      (any?* t) true
      (and (symbol? t) (contains? base-tests t)) ((get base-tests t) v)
      (kind/literal-type? t) (list '= t v)
      (map? t)
      (conj-test (cons (list 'map? v)
                       (for [[k kt] (sort-by (comp str key) t)
                             :let [g (list 'get v k)]]
                         (if (prop/opt-type? kt)
                           (let [inner (st (second kt) g)]
                             (if (true? inner) true (list 'or (list 'nil? g) inner)))
                           (conj-test [(list 'contains? v k) (st kt g)])))))
      (and (seq? t) (= 'Opt (first t)))
      (let [inner (st (second t) v)] (if (true? inner) true (list 'or (list 'nil? v) inner)))
      (and (seq? t) (= 'Vec (first t))) (each 'vector? (second t))
      (and (seq? t) (= 'Set (first t))) (each 'set? (second t))
      (and (seq? t) (= 'List (first t)))
      (let [x (fresh) inner (st (second t) x)]
        (conj-test [(list 'or (list 'nil? v) (list 'sequential? v))
                    (when-not (true? inner) (list 'every? (list 'fn [x] inner) v))]))
      (and (seq? t) (= 'Map (first t)))
      (let [x (fresh) kt (st (second t) (list 'key x)) vt (st (nth t 2) (list 'val x))]
        (conj-test [(list 'map? v)
                    (when-not (and (true? kt) (true? vt)) (list 'every? (list 'fn [x] (conj-test [kt vt])) v))]))
      (and (seq? t) (contains? '#{Tuple &} (first t)))
      (conj-test (concat [(list 'vector? v) (list '= (count (rest t)) (list 'count v))]
                         (map-indexed (fn [i a] (st a (list 'nth v i))) (rest t))))
      (and (seq? t) (= 'Or (first t)))
      (let [ts (map #(st % v) (rest t))] (if (some true? ts) true (cons 'or ts)))
      :else (list `conforms-in? (list 'quote spec-ns) (list 'quote t) v)))))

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

(defn join
  "The shape values of shape a and of shape b both have: the one shape
  when they are the same, a map of the keys both have for two maps, and
  Any otherwise.  nil is no value yet."
  [a b]
  (cond (nil? a) b
        (nil? b) a
        (= a b) a
        (and (map? a) (map? b))
        (into {} (for [k (keys a) :when (contains? b k)] [k (join (get a k) (get b k))]))
        (and (contains? '#{Int Nat} a) (contains? '#{Int Nat} b)) 'Int
        :else 'Any))

(defn- literal-shape [f]
  (cond (string? f) 'String
        (keyword? f) 'Keyword
        (int? f) 'Int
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

(defn- key-of
  "The shape of key k of a value of shape t."
  [t k]
  (if (map? t)
    (let [kt (get t k 'Any)] (if (prop/opt-type? kt) 'Any kt))
    'Any))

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
      :else
      (let [h (head f)]
        (cond
          (and (= 'get h) (= 3 (count f)) (keyword? (nth f 2))) (key-of (ty (second f)) (nth f 2))
          (and (= 'assoc h) (even? (count f)) (map? (ty (second f))) (every? keyword? (take-nth 2 (drop 2 f))))
          (into (ty (second f)) (for [[k x] (partition 2 (drop 2 f))] [k (ty x)]))
          (and (= 'if h) (<= 3 (count f) 4)) (join (ty (nth f 2)) (if (= 4 (count f)) (ty (nth f 3)) 'Unit))
          (contains? int-ops h) (if (every? #(contains? '#{Int Nat} (ty %)) (rest f)) 'Int 'Any)
          (contains? bool-ops h) 'Bool
          (= 'str h) 'String
          :else 'Any)))))

(defn shown-any?
  "Is any part of shape t Any: does it fall short of saying what the
  value is?"
  [t]
  (boolean (some #(contains? '#{Any Any!} %) (tree-seq coll? #(if (map? %) (vals %) (seq %)) (prop/plain t)))))
