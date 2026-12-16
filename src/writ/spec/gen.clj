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

(declare with-other-keys-of)

(defn- refinement-gen
  "The generator of refinement r's values; a refined record's, drawing a
  law's values, now and then with a key it does not name."
  [r tenv]
  ;; the keywords only: a number inside a refined value is set to
  ;; the code's own at its boundaries, and a filter fed the code's
  ;; small numbers would pass on all-zero values rather than starve
  (with-other-keys-of r
    (if-let [seeds (and (:gen-for r) (not-empty (into {} (filter (comp seq val)) (select-keys (:writ.spec/seeds tenv) ['Keyword :writ.spec/fields]))))]
      ((:gen-for r) seeds)
      (:gen r))))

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
    (Float! Double!) (gen/frequency [[4 finite-double] [1 (gen/return ##NaN)]])
    Unit (gen/return nil)
    Any (gen/one-of [gen/small-integer gen/string-alphanumeric gen/keyword
                     (gen/vector gen/small-integer)])
    Any! (gen/one-of [gen/small-integer gen/string-alphanumeric gen/keyword
                      (gen/return ##NaN) finite-double
                      (gen/vector (gen/one-of [gen/small-integer (gen/return ##NaN)]))])
    (if-let [[d args] (data-decl t tenv)]
      (data-gen d args t tenv)
      (fail! "cannot generate values of type `" t "`: declare it with `data`"))))

(def ^:dynamic *other-keys*
  "Whether a record drawn now and then holds a key it does not name, as
  a value of its type may (a record type is open): a law's values are so
  drawn (writ.spec.laws), so one that reads a record's other keys meets
  one.  Read when the generator is built."
  false)

(def other-key
  "The key a record drawn with a key it does not name holds."
  :writ.spec/other)

(defn- with-other-keys
  "Record generator g, now and then with `other-key` assoc'd, unless the
  record names it."
  [t g]
  (if (or (not *other-keys*) (contains? t other-key))
    g
    (gen/frequency [[5 g] [1 (gen/fmap (fn [[m v]] (assoc m other-key v)) (gen/tuple g gen/small-integer))]])))

(defn- with-other-keys-of
  "Refinement r's generator g, now and then with `other-key` assoc'd when r
  refines a record: its generator is built with the spec's types, apart
  from a law's draws, so its records, a record-type's say, held no other
  key.  A value the key takes out of r (a Closed record's) is drawn
  without it."
  [r g]
  (let [base (plain (:base r))
        pred (:pred r)]
    (if (or (not *other-keys*) (not (map? base)) (contains? base other-key) (not (fn? pred)))
      g
      (gen/frequency [[5 g] [1 (gen/fmap (fn [[m v]]
                                           (let [m' (assoc m other-key v)]
                                             (if (try (pred m') (catch Throwable _ false)) m' m)))
                                         (gen/tuple g gen/small-integer))]]))))

(defn- record-gen
  "A record: a map with its keys, an (Opt T) key now absent, now nil,
  now set; and, drawing a law's values, now and then a key it does not
  name (`*other-keys*`)."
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
    (with-other-keys t
      (gen/fmap (fn [vs] (into {} (remove #(= :writ.spec/absent (second %))) (map vector ks vs)))
                (apply gen/tuple (map key-gen ks))))))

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

(defn type->gen
  "The test.check generator for values of type `t`."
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
