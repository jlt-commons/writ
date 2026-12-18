(ns writ.spec.gen
  "Generators: test.check generators for writ's types, a spec's data
  types and its refinements."
  (:require [clojure.walk :as walk]
            [clojure.string :as str]
            [writ.kind :as kind]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.rose-tree :as rose]
            [writ.spec.surface :refer [fail!]]
            [writ.spec.prop :refer [conforms? ctor-info data-decl opt-type? plain refinement]]))

;; --- generators ---------------------------------------------------------------
;; Values come from test.check generators built from the spec's types, so a
;; failure shrinks through test.check's rose trees and a seed replays it.

(defn- mentions? [t nm]
  (boolean (some #{nm} (tree-seq #(or (seq? %) (map? %)) #(if (map? %) (vals %) (seq %))
                                 (if (or (seq? t) (map? t)) t (list t))))))

(declare type->gen)

(defn- int-rose
  "n with the shrinks test.check gives an integer: 0 first, then halfway
  back to n, and so on, each shrinking again."
  [n]
  (rose/make-rose n (map (fn [d] (int-rose (- n d)))
                         (take-while #(not= 0 %) (iterate #(quot % 2) n)))))

(defn- seed-gen
  "One of a code's literals.  gen/elements shrinks only to the literals
  listed before it, so a failing 251 stays near 251; an integer literal
  here shrinks as any integer does, toward the smallest that still fails."
  [seeds]
  (gen/gen-fmap (fn [r] (rose/bind r #(if (integer? %) (int-rose %) (rose/pure %))))
                (gen/elements seeds)))

(declare collection-type?)

(defn- data-gen
  "A data value is a vector headed by its constructor keyword: [:Leaf],
  [:Node l v r].  Recursive fields get half the size, and at size 0 only
  the constructors that do not recurse are picked, so values stay finite.
  A recursive field that is a collection, a tree's (List Tree) of
  children, is also at most the root of that size long, as a collection
  inside another is: each child gets the half size too, and a list of
  half-size children per level would multiply a tree past any test."
  [d args nm tenv]
  (let [ctors (sort-by str (keys (:ctors d)))
        fields (fn [c] (:fields (ctor-info d args c)))
        base (remove (fn [c] (some #(mentions? % nm) (fields c))) ctors)
        ctor-gen (fn [c size]
                   (let [k (keyword (name c))
                         fs (fields c)]
                     (if (empty? fs)
                       (gen/return [k])
                       (gen/fmap #(into [k] %)
                                 (apply gen/tuple
                                        (map #(gen/resize (quot size 2)
                                                          (type->gen % (cond-> tenv
                                                                         (and (mentions? % nm) (collection-type? % tenv))
                                                                         (assoc :writ.spec/nested true))))
                                             fs))))))]
    (gen/sized (fn [size]
                 (let [pick (if (and (<= size 1) (seq base)) base ctors)]
                   (gen/one-of (mapv #(ctor-gen % size) pick)))))))

(def ^:private any-string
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

(deftype GenFn [seed results calls]
  clojure.lang.IFn
  (invoke [this] (.applyTo this nil))
  (invoke [this a] (.applyTo this (list a)))
  (invoke [this a b] (.applyTo this (list a b)))
  (invoke [this a b c] (.applyTo this (list a b c)))
  (invoke [this a b c d] (.applyTo this (list a b c d)))
  (invoke [this a b c d e] (.applyTo this (list a b c d e)))
  (invoke [this a b c d e f] (.applyTo this (list a b c d e f)))
  (invoke [this a b c d e f g] (.applyTo this (list a b c d e f g)))
  (invoke [this a b c d e f g h] (.applyTo this (list a b c d e f g h)))
  (applyTo [_ args]
    (let [k (if (= 1 (count args)) (first args) (vec args))
          ;; a fn's hash is its identity, which a replay does not share,
          ;; so a fn among the arguments counts as any fn: the answer is
          ;; still the same for the same arguments
          stable (walk/postwalk #(if (and (ifn? %) (not (coll? %)) (not (keyword? %)) (not (symbol? %))) :writ.spec/fn %) k)
          r (gen/generate results 20 (hash [seed stable]))]
      (swap! calls assoc k r)
      r)))

(defmethod print-method GenFn [g ^java.io.Writer w]
  (.write w (str "(fn {" (str/join ", " (for [[k v] (sort-by (comp pr-str key) @(.-calls g))]
                                          (str (pr-str k) " " (pr-str v))))
                 "})")))

(defn- fn-gen
  "Pure fns returning values of result generator g: each answers the same
  arguments the same way, as a table drawn once per argument from its own
  seed.  One prints as the calls it answered."
  [g]
  (gen/fmap (fn [seed] (GenFn. seed g (atom {}))) (gen/choose 0 1000000)))

(def ^:private finite-double
  (gen/double* {:NaN? false :infinite? false}))

(defrecord Drawn [a b])

(def ^:private edge-values
  "The values code most often gets wrong: nothing, the empty ones, zero
  and the infinities."
  (gen/elements [nil false true 0 "" [] {} #{} () :k 0.0 ##Inf ##-Inf]))

(def ^:private scalar-values
  (gen/one-of [gen/small-integer gen/large-integer finite-double any-string gen/keyword
               gen/keyword-ns gen/symbol gen/char gen/boolean]))

(defn- any-value*
  [nan?]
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

(defn- any-value
  "Any value at all, for the keys an open record does not name (the
  kernel reads them as any CljM.V): the edges, nil, the empty collections, the
  infinities, now and then a NaN when nan? (Clojure's = says a NaN is not
  itself), and scalars of every kind, small nested vectors, lists, sets,
  maps and records of them: the values of Any (Any! when nan?).  No fns:
  a value of Any is data.  The kernel's CljM.V has no fn, so its codec
  could not take a value that held one (clj-model-values-test), and the
  prover reads a value of Any as no fn (fn? is false of it).  A fn's
  equality is its identity, which a value's encoding cannot carry, and a
  call of one is code no law sees.  Shrinks toward the edges."
  [nan?]
  (any-values (boolean nan?)))

(defn- domain-size
  "How many values type t has, when it is a handful: a Bool, a refinement
  of an integer over a finite range, an enumeration.  nil for a type with
  many.  A refinement of a finite type has at most its base's values."
  [t tenv]
  (let [t (plain t)]
    (cond
      (= 'Bool t) 2
      (= 'Unit t) 1
      (refinement t tenv) (let [r (refinement t tenv)]
                            (or (some-> (:window r) count)
                                (when-not (:window r) (domain-size (:base r) tenv))))
      (and (symbol? t) (data-decl t tenv))
      (let [[d args] (data-decl t tenv)
            cs (keys (:ctors d))]
        (when (and (seq cs) (every? #(empty? (:fields (ctor-info d args %))) cs))
          (count cs)))
      :else nil)))

(defn- record-field-type
  "The type of field k of a record type r, or of the record a refinement
  refines."
  [r k tenv]
  (let [r (plain r)]
    (cond (map? r) (get r k)
          (refinement r tenv) (record-field-type (:base (refinement r tenv)) k tenv)
          :else nil)))

(defn- collection-type?
  "Is t a collection whose length its generator chooses from the size?"
  [t tenv]
  (let [t (plain t)]
    (or (and (seq? t) (contains? '#{List Vec Set Map} (first t)))
        (and (kind/index-type? t) (not (data-decl t tenv))))))

(defn- element-gen
  "The generator of a collection's elements of type t.  An element that is
  itself a collection is at most the square root of the size long, so a
  map of vectors stays near the size rather than its square; the values
  inside keep the whole size, so a number in a nested vector is as large
  as one anywhere.  A collection of a type with few values keeps the
  whole size."
  [t tenv]
  (let [tenv (dissoc tenv :writ.spec/nested)
        t* (plain t)
        ;; a vector of a few values, such as a queue of members, keeps the
        ;; whole size: its elements cost little, and its repeats are the point
        few? (and (seq? t*) (contains? '#{List Vec Set} (first t*)) (domain-size (second t*) tenv))]
    (type->gen t (cond-> tenv (and (collection-type? t tenv) (not few?)) (assoc :writ.spec/nested true)))))

(defn- max-length
  "The longest a collection may be at size s: s, its root when the
  collection is inside another, and no more than cap."
  [tenv s cap]
  (cond-> (if (:writ.spec/nested tenv) (long (Math/sqrt s)) s)
    cap (min cap)))

(defn- capped-vector
  "A vector of g, no longer than max-length allows."
  [g tenv cap]
  (if (or cap (:writ.spec/nested tenv))
    (gen/sized (fn [s] (gen/vector g 0 (max-length tenv s cap))))
    (gen/vector g)))

(defn- keys-first
  "A generator of [[key value] ...] with distinct keys: the keys drawn as
  a vector the size long, as many as a collection's entries, and a value
  made for each distinct one.  As many keys come out as when whole
  entries are drawn and those that share a key dropped, but no value is
  made to be dropped: a map over three titles draws its values three
  times, not fifty."
  [kg vg tenv]
  (gen/sized
    (fn [s]
      (gen/bind (gen/vector kg 0 (max-length tenv s nil))
                (fn [ks]
                  (let [ks (vec (distinct ks))]
                    (if (empty? ks)
                      (gen/return [])
                      (gen/fmap #(mapv vector ks %) (apply gen/tuple (repeat (count ks) vg))))))))))

(defn- with-twins
  "Values of g, a map of records, and now and then with one record a copy
  of another but for its key, and a field that holds its key: two lots of
  one sku that expire together, two jobs alike but for their ids.  Drawn
  apart, records almost never agree in every field an order compares, and
  where they do the tie-break decides.  The choice is drawn beside the
  value, so it shrinks as g's own do, and the choice toward no twin."
  [g]
  (gen/frequency
    [[3 g]
     [1 (gen/fmap (fn [[m i j]]
                    (let [ks (vec (keys m))]
                      (if (< (count ks) 2)
                        m
                        (let [from (nth ks (mod i (count ks)))
                              to (nth ks (mod j (count ks)))
                              a (get m from)
                              b (get m to)]
                          (if (and (map? a) (map? b) (not= from to))
                            (assoc m to (reduce-kv (fn [x f v] (if (= v to) (assoc x f v) x)) a b))
                            m)))))
                  (gen/tuple g gen/nat gen/nat))]]))

(defn index-records
  "Records for an index keyed by k.  When its key type has few values,
  the keys are drawn first and a record made for each, its key set: a
  record that would land on a key already taken is never made."
  [r k tenv]
  (if-let [kt (when (domain-size (record-field-type r k tenv) tenv) (record-field-type r k tenv))]
    (gen/fmap (fn [kvs] (into [] (comp (map (fn [[kk rec]] (if (map? rec) (assoc rec k kk) rec)))
                                       (filter #(conforms? r % tenv)))
                              kvs))
              (keys-first (type->gen kt tenv) (element-gen r tenv) tenv))
    (capped-vector (element-gen r tenv) tenv nil)))

(defn- refinement-gen
  "The generator of refinement r's values."
  [r tenv]
  ;; the keywords only: a number inside a refined value is set to
  ;; the code's own at its boundaries, and a filter fed the code's
  ;; small numbers would pass on all-zero values rather than starve
  (if-let [seeds (and (:gen-for r) (not-empty (into {} (filter (comp seq val)) (select-keys (:writ.spec/seeds tenv) ['Keyword :writ.spec/fields]))))]
    ((:gen-for r) seeds)
    (:gen r)))

(defn- seeded-gen
  "A law's own values of named type t: now and then, one of the scalars
  the target's code mentions, since the code branches on exactly those."
  [t tenv]
  (let [seeds (vec (get-in tenv [:writ.spec/seeds t]))
        plain (type->gen t (update tenv :writ.spec/seeds dissoc t))
        tags (vec (filter keyword? seeds))]
    (gen/frequency
      (cond-> [[3 plain] [1 (seed-gen seeds)]]
        ;; code that dispatches on a tag, (case (first ret) :reply ...),
        ;; wants tagged vectors: one of its keywords, then a few values
        (and (= 'Any t) (seq tags))
        (conj [2 (gen/fmap (fn [[k xs]] (into [k] xs))
                           (gen/tuple (gen/elements tags)
                                      (gen/vector (gen/one-of [plain (seed-gen seeds)]) 0 3)))])))))

(defn- named-type-gen
  "The generator of a type named by symbol t: a built-in, or a data type."
  [t tenv]
  (case t
    Nat gen/nat
    Int gen/small-integer
    Bool gen/boolean
    Char gen/char-alpha
    String any-string
    Keyword gen/keyword
    Symbol gen/symbol
    (Float Double) finite-double
    ;; a ! type's values take in NaN, alone and inside a vector
    (Float! Double!) (gen/frequency [[8 finite-double] [2 (gen/return ##NaN)] [1 (gen/elements [##Inf ##-Inf])]])
    Unit (gen/return nil)
    ;; any data value, at any depth; Any's with no NaN in it.  The kernel's codec of Any is
    ;; any CljM.V, which takes in every one (writ.lean.clj-model.laws, clj-model-values-test)
    Any (any-value false)
    Any! (any-value true)
    (if-let [[d args] (data-decl t tenv)]
      (data-gen d args t tenv)
      (fail! "cannot generate values of type `" t "`: declare it with `data`"))))

(def ^:dynamic *other-keys*
  "Whether a record drawn now and then holds a key it does not name, as
  a value of its type may (a record type is open): a law's values are so
  drawn (writ.spec.laws), so one that reads a record's other keys meets
  one.  A vector, a pool (`search-pool`): each record's other keys, when
  it has some, one of the pool's entries.  Read when the generator is
  built."
  false)

(def other-key
  "The key a record drawn with a key it does not name most often holds,
  and the one a counterexample's other key shrinks to."
  :writ.spec/other)

(def ^:private other-key-name
  "A key a record does not name: most often `other-key`, else a keyword,
  a string or an integer.  Shrinks toward `other-key`."
  (gen/frequency [[3 (gen/return other-key)]
                  [2 gen/keyword]
                  [1 any-string]
                  [1 gen/small-integer]]))

(def ^:private other-key-draw
  "Whether one record gets keys it does not name, and the entries: one or
  two of them, each value any value at all (any-value, NaN among them,
  often).  Shrinks toward none, and toward one entry under `other-key`."
  (gen/frequency [[1 (gen/return nil)]
                  [3 (gen/vector (gen/tuple other-key-name (any-value true)) 1 2)]]))

(def ^:private other-key-draws
  "The draws of a value's records, one per record met (other-keys): none
  for three values in four, so a value of many records, a state of
  nested ones, is as often as one of a single record left as drawn, and
  a search from it as often one already made; else three records in
  four get other keys.  About one record in five gets them.  Shrinks
  toward none."
  (gen/frequency [[3 (gen/return [])]
                  [1 (gen/vector other-key-draw)]]))

(defn search-pool
  "The other keys a law that searches the runs from its values draws
  from, the same for the same seed: :writ.spec/other holding 0, holding
  a NaN, and three draws of other-key-draw's, any value at all under any
  key.  Each distinct start of a search costs a search of its own, so
  such a law's values hold few distinct other keys, but of every kind.
  Shrinks toward the first."
  [seed]
  (into [[[other-key 0]] [[other-key ##NaN]]]
        (gen/generate (gen/vector (gen/vector (gen/tuple other-key-name (any-value true)) 1 2) 3) 30 seed)))

(defn- pool-other-key-draws
  "The draws when `*other-keys*` is a pool: one of its entries in about
  one record in six.  Shrinks toward none."
  [pool]
  (gen/vector (gen/frequency [[5 (gen/return nil)]
                              [1 (gen/elements pool)]])))

(declare other-keys)

(defn- other-keys-in-record
  "Record value v of record type t with other keys put in its fields, and
  in it unless top? is false; never a key t names.  [value draws-left]."
  [t tenv v ds top?]
  (if-not (map? v)
    [v ds]
    (let [[v ds] (reduce (fn [[m ds] k]
                           (if (contains? m k)
                             (let [[x ds] (other-keys (get t k) tenv (get m k) ds)] [(assoc m k x) ds])
                             [m ds]))
                         [v ds] (sort-by str (keys t)))
          d (first ds)]
      ;; a key t names is never drawn as another: it holds its own type
      [(if top? (reduce (fn [m [k x]] (if (contains? t k) m (assoc m k x))) v d) v) (rest ds)])))

(defn- other-keys-in-refinement
  "Value v of refinement r with other keys put in, where r's predicate
  still holds of it: with one in v itself, or else only deeper (a Closed
  record has none of its own), or else as drawn.  [value draws-left]."
  [r tenv v ds]
  (let [base (plain (:base r))
        pred (:pred r)
        ok? #(try (boolean (pred %)) (catch Throwable _ false))
        walk (fn [top?] (if (and (map? base) (every? #(or (keyword? %) (kind/literal-type? %)) (keys base)))
                          (other-keys-in-record base tenv v ds top?)
                          (other-keys base tenv v ds)))
        [v1 ds1] (walk true)]
    (cond (not (fn? pred)) [v ds1]
          (ok? v1) [v1 ds1]
          :else (let [[v2] (walk false)] [(if (ok? v2) v2 v) ds1]))))

(defn- other-keys-in-elems
  "Each of xs, of type t, with other keys put in.  [values draws-left]."
  [t tenv xs ds]
  (reduce (fn [[out ds] x] (let [[y ds] (other-keys t tenv x ds)] [(conj out y) ds])) [[] ds] xs))

(defn- other-keys-in-data
  "Data value v, [:Ctor fields...], of a data type of no parameters, with
  other keys put in its fields.  [value draws-left]."
  [t tenv v ds]
  (let [[d args] (data-decl t tenv)
        c (when (and (vector? v) (keyword? (first v))) (symbol (name (first v))))
        fs (when (and c (contains? (:ctors d) c)) (:fields (ctor-info d args c)))]
    (if (and fs (= (count fs) (count (rest v))))
      (let [[ys ds] (reduce (fn [[out ds] [ft x]] (let [[y ds] (other-keys ft tenv x ds)] [(conj out y) ds]))
                            [[] ds] (map vector fs (rest v)))]
        [(into [(first v)] ys) ds])
      [v ds])))

(defn- other-keys-in-seq
  "Elements of a Vec or List value v with other keys put in, v's kind kept."
  [et tenv v ds]
  (if (sequential? v)
    (let [[ys ds] (other-keys-in-elems et tenv v ds)]
      [(cond (vector? v) ys (list? v) (apply list ys) :else (seq ys)) ds])
    [v ds]))

(defn- other-keys-in-set
  "A Set value's elements with other keys put in; as drawn where two
  became one."
  [et tenv v ds]
  (if (set? v)
    (let [[ys ds] (other-keys-in-elems et tenv v ds)]
      [(if (= (count v) (count (set ys))) (set ys) v) ds])
    [v ds]))

(defn- other-keys-in-vals
  "A map value's vals, each of type vt, with other keys put in."
  [vt tenv v ds]
  (if (map? v)
    (let [[ys ds] (other-keys-in-elems vt tenv (vals v) ds)] [(zipmap (keys v) ys) ds])
    [v ds]))

(defn- other-keys-in-map
  "A (Map K V) value's keys and vals with other keys put in; its keys as
  drawn where two became one."
  [kt vt tenv v ds]
  (if (map? v)
    (let [[ks ds] (other-keys-in-elems kt tenv (keys v) ds)
          [vs ds] (other-keys-in-elems vt tenv (vals v) ds)]
      [(zipmap (if (= (count v) (count (set ks))) ks (keys v)) vs) ds])
    [v ds]))

(defn- other-keys-in-tuple
  [as tenv v ds]
  (if (and (vector? v) (= (count v) (count as)))
    (reduce (fn [[out ds] [a x]] (let [[y ds] (other-keys a tenv x ds)] [(conj out y) ds]))
            [[] ds] (map vector as v))
    [v ds]))

(defn- other-keys-in-compound
  "other-keys of a value of a type applied to arguments, (h a ...)."
  [[h & as] tenv v ds]
  (case h
    Opt (if (nil? v) [v ds] (other-keys (first as) tenv v ds))
    Or (if-let [a (first (filter #(conforms? % v tenv) as))] (other-keys a tenv v ds) [v ds])
    (Vec List) (other-keys-in-seq (first as) tenv v ds)
    Set (other-keys-in-set (first as) tenv v ds)
    Map (other-keys-in-map (first as) (second as) tenv v ds)
    Tuple (other-keys-in-tuple as tenv v ds)
    [v ds]))

(defn- other-keys
  "Value v of type t with keys it does not name put now and then in a
  record it holds, at any depth: a record's field, an element of a Vec,
  List, Set or Tuple, a Map's key or value, an Opt's or an Or's value, a
  refinement's and a data value's.  A record type is open, so each is still a value of its type;
  a refinement's predicate must still hold, so a Closed record never
  gets one.  ds are the draws, one per record met, in order.  [value
  draws-left]."
  [t tenv v ds]
  (let [t (plain t)]
    (cond
      (empty? ds) [v ds]
      (refinement t tenv) (other-keys-in-refinement (refinement t tenv) tenv v ds)
      (and (map? t) (seq t)) (other-keys-in-record t tenv v ds true)
      (and (symbol? t) (data-decl t tenv)) (other-keys-in-data t tenv v ds)
      (and (kind/index-type? t) (not (data-decl t tenv)))
      (other-keys-in-vals (:of (kind/index-parts t)) tenv v ds)
      (seq? t) (other-keys-in-compound t tenv v ds)
      :else [v ds])))

(defn- holds-records?
  "May a value of type t hold a record, at any depth?  seen, the named
  types on the way, so a recursive data type is walked once."
  ([t tenv] (holds-records? t tenv #{}))
  ([t tenv seen]
   (let [t (plain t)
         in? #(holds-records? % tenv (conj seen t))]
     (cond
       (contains? seen t) false
       (refinement t tenv) (in? (:base (refinement t tenv)))
       (map? t) (boolean (seq t))
       (and (symbol? t) (data-decl t tenv))
       (let [[d args] (data-decl t tenv)]
         (boolean (some (fn [c] (some in? (:fields (ctor-info d args c)))) (keys (:ctors d)))))
       (kind/index-type? t) true
       (seq? t) (boolean (some in? (rest t)))
       :else false))))

(defn- with-other-keys
  "Generator g of type t's values, each record in a value now and then
  with keys it does not name, at any depth (other-keys).  The draws come beside the
  value, so they shrink as it does and toward none.  A type that holds no
  record keeps g, and so its draws."
  [t tenv g]
  (if (holds-records? t tenv)
    (gen/fmap (fn [[v ds]] (first (other-keys t tenv v (seq ds))))
              (gen/tuple g (if (vector? *other-keys*) (pool-other-key-draws *other-keys*) other-key-draws)))
    g))

(defn- record-gen
  "A record: a map with its keys, an (Opt T) key now absent, now nil,
  now set.  A law's draws put in, now and then, a key it does not name
  (with-other-keys)."
  [t tenv]
  (let [ks (vec (sort-by str (keys t)))
        key-gen (fn [k]
                  (let [kt (get t k)]
                    (if (opt-type? kt)
                      (gen/frequency [[1 (gen/return :writ.spec/absent)]
                                      [1 (gen/return nil)]
                                      [3 (type->gen (second kt) tenv)]])
                      (let [g (type->gen kt tenv)
                            fs (get-in tenv [:writ.spec/seeds :writ.spec/fields k])
                            ss (get-in tenv [:writ.spec/seeds :writ.spec/strings k])]
                        (cond
                          (and (seq fs) (= 'Keyword (plain kt))) (gen/frequency [[1 g] [3 (gen/elements (vec (sort fs)))]])
                          ;; the strings the code tests the field against
                          (and (seq ss) (= 'String (plain kt))) (gen/frequency [[3 g] [1 (gen/elements (vec (sort ss)))]])
                          :else g)))))]
    (gen/fmap (fn [vs] (into {} (remove #(= :writ.spec/absent (second %))) (map vector ks vs)))
              (apply gen/tuple (map key-gen ks)))))

(defn- index-gen
  "An index: records, each kept under its key, and one that would share
  a key or a unique field with one before it left out."
  [t tenv]
  (let [{k :key r :of u :unique} (kind/index-parts t)
        g (gen/fmap (fn [rs]
                      (reduce (fn [m x]
                                (if (or (contains? m (get x k))
                                        (some (fn [f] (some #(= (get x f) (get % f)) (vals m))) u))
                                  m
                                  (assoc m (get x k) x)))
                              {} rs))
                    (index-records r k tenv))]
    ;; a unique field a twin would share is left out
    (if (seq u) g (with-twins g))))

(defn- list-gen
  "A (List T) is any seq Clojure hands around: a list, a vector, a lazy
  seq or nil.  Shrinking prefers the list."
  [et tenv]
  (let [g (element-gen et tenv)
        v (capped-vector g tenv nil)
        l (if (:writ.spec/nested tenv) (gen/fmap #(apply list %) v) (gen/list g))]
    (gen/frequency [[3 l]
                    [3 v]
                    [2 (gen/fmap #(map identity %) l)]
                    [1 (gen/return nil)]])))

(defn- map-gen
  "A (Map K V): keys first, when they have few values, so a map over
  three keys never draws fifty values to keep three."
  [kt vt tenv]
  (let [kg (element-gen kt tenv)
        vg (element-gen vt tenv)]
    (cond (domain-size kt tenv) (gen/fmap #(into {} %) (keys-first kg vg tenv))
          (:writ.spec/nested tenv) (gen/sized (fn [s] (gen/map kg vg {:max-elements (max-length tenv s nil)})))
          :else (gen/map kg vg))))

(defn- compound-gen
  "The generator of a type applied to arguments, (h a ...)."
  [t tenv]
  (let [[h & as] t
        el #(type->gen (nth as %) tenv)]
    (case h
      Opt (gen/frequency [[1 (gen/return nil)] [3 (el 0)]])
      Or (gen/one-of (mapv #(type->gen % tenv) as))
      List (list-gen (nth as 0) tenv)
      Vec (capped-vector (element-gen (nth as 0) tenv) tenv nil)
      Set (let [g (element-gen (nth as 0) tenv)]
            (if (:writ.spec/nested tenv)
              (gen/sized (fn [s] (gen/set g {:max-elements (max-length tenv s nil)})))
              (gen/set g)))
      Map (map-gen (nth as 0) (nth as 1) tenv)
      (Tuple &) (apply gen/tuple (map #(type->gen % tenv) as))
      -> (fn-gen (type->gen (last t) tenv))
      (if-let [[d args] (data-decl t tenv)]
        (data-gen d args h tenv)
        (fail! "cannot generate values of type `" (pr-str t) "`")))))

(declare type->gen*)

(defn type->gen
  "The test.check generator for values of type `t`; drawing a law's
  values (`*other-keys*`), each record in one now and then holds a key it
  does not name, at any depth."
  [t tenv]
  (let [t* (plain t)]
    (cond
      ;; a fn's results are drawn as a law's values are, so a record it
      ;; returns holds other keys now and then too
      (and *other-keys* (seq? t*) (= '-> (first t*))) (fn-gen (type->gen (last t*) tenv))
      *other-keys* (with-other-keys t tenv (binding [*other-keys* false] (type->gen* t tenv)))
      :else (type->gen* t tenv))))

(defn- type->gen*
  [t tenv]
  (let [t (plain t)]
    (cond
      (refinement t tenv) (refinement-gen (refinement t tenv) tenv)

      (and (symbol? t) (seq (get-in tenv [:writ.spec/bias t])))
      (gen/frequency [[1 (type->gen t (update tenv :writ.spec/bias dissoc t))]
                      [3 (gen/elements (vec (get-in tenv [:writ.spec/bias t])))]])

      (and (symbol? t) (seq (get-in tenv [:writ.spec/seeds t]))) (seeded-gen t tenv)
      (symbol? t) (named-type-gen t tenv)
      ;; a literal type has its one value
      (kind/literal-type? t) (gen/return t)
      (map? t) (record-gen t tenv)
      (and (kind/index-type? t) (not (data-decl t tenv))) (index-gen t tenv)
      (seq? t) (compound-gen t tenv)
      :else (fail! "cannot generate values of type `" (pr-str t) "`"))))

(def ^:dynamic *parallel*
  "Whether par-map may spread its work over threads: false under a check
  with {:parallel false}, and inside a par-map's own work, so a nested one
  runs on the thread it is given."
  true)

(defn par-map
  "(mapv f xs), the calls spread over one thread a processor.  The results
  keep the order of xs; the first exception a call threw, in that order,
  is thrown again."
  [f xs]
  (let [xs (vec xs)
        n (min (count xs) (.availableProcessors (Runtime/getRuntime)))]
    (if (or (not *parallel*) (< n 2))
      (mapv f xs)
      (let [next-i (atom -1)
            out (object-array (count xs))
            work (fn []
                   (binding [*parallel* false]
                     (loop []
                       (let [i (swap! next-i inc)]
                         (when (< i (count xs))
                           (aset out i (try {:ok (f (nth xs i))} (catch Throwable e {:thrown e})))
                           (recur))))))]
        (run! deref (doall (repeatedly n #(future (work)))))
        (mapv #(if (contains? % :thrown) (throw (:thrown %)) (:ok %)) out)))))

(defn draw
  "The value of type t drawn at size and seed.  The draw is deterministic,
  so a check makes it once: (:draws ctx), an atom, keeps it for every
  stand-in and law that asks for the same one."
  [ctx t size seed]
  (let [make #(gen/generate (type->gen t (:tenv ctx)) size seed)]
    (if-let [cache (:draws ctx)]
      ;; a delay, so threads that want the same draw at once make it once
      (let [k [t size seed]]
        @(or (get @cache k)
             (get (swap! cache #(if (contains? % k) % (assoc % k (delay (make))))) k)))
      (make))))
