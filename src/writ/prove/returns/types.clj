(ns writ.prove.returns.types
  "The types the return check gives terms.

  A type is a law's (Nat, Int, Bool, Keyword, String, Symbol, (List T),
  (Vec T), (Set T), (Maybe T), (Map K V), (Tuple A B), a record's map of
  keys to types, a data type's name) or one of the check's own: Nil, nil's;
  None, of what never returns; Any, of what is not known; (::Seq T), any
  non-nil sequence (vector, list, lazy seq, range, repeat); (::Ne T), nil or a
  sequence that has an element, what seq and next give; (::Entry K V), a
  map entry, what iterating a map yields; (::HashMap K V), an unsorted map
  (subtype of (Map K V)); and (::HashSet T), an unsorted set (subtype of
  (Set T)).  Internal compound heads are namespaced keywords so they never
  collide with user-defined data type symbols.  (Vec T) is a Clojure vector
  (vector?, length <= Integer/MAX_VALUE).  A type says what a term's value
  is where it returns, not that it does.")

(defn seq-type?
  "Is ty the type of a sequence, or of one or nil?"
  [ty]
  (and (seq? ty) (contains? #{'List 'Vec ::Seq ::Ne} (first ty))))

(defn vec-type? [ty] (and (seq? ty) (= 'Vec (first ty))))

(defn vector-valued?
  "Is every value of ty a Clojure vector?"
  [ty]
  (or (vec-type? ty) (= 'None ty)))

(defn vector-params-ok?
  "Do argument types tys satisfy every vector-specialized parameter of def d?"
  [{:keys [params vector-params]} tys]
  (or (empty? vector-params)
      (and (= (count params) (count tys))
           (every? (fn [[p ty]] (or (not (contains? vector-params p)) (vector-valued? ty)))
                   (map vector params tys)))))

(defn- non-nil-seq? [ty] (and (seq? ty) (contains? #{'Vec ::Seq} (first ty))))

(defn maybe-type? [ty] (and (seq? ty) (= 'Maybe (first ty))))
(defn hash-map-of? [ty] (and (seq? ty) (= ::HashMap (first ty))))
(defn map-of? [ty] (and (seq? ty) (contains? #{'Map ::HashMap} (first ty))))
(defn hash-set-of? [ty] (and (seq? ty) (= ::HashSet (first ty))))
(defn set-of? [ty] (and (seq? ty) (contains? #{'Set ::HashSet} (first ty))))
(defn entry-of? [ty] (and (seq? ty) (= ::Entry (first ty))))
(defn tuple-type? [ty] (and (seq? ty) (contains? #{'Tuple ::Entry} (first ty))))

(defn bare
  "ty with no (Maybe) around it."
  [ty]
  (if (maybe-type? ty) (second ty) ty))

(defn maybe
  "The type of a value of ty, or nil."
  [ty]
  (cond (= 'None ty) 'Nil
        (contains? '#{Any Nil} ty) ty
        (or (maybe-type? ty) (and (seq-type? ty) (not (non-nil-seq? ty)))) ty
        :else (list 'Maybe ty)))

(declare join)

(defn- join-nil
  "The type of nil or a value of ty."
  [ty]
  (if (non-nil-seq? ty) (list 'List (second ty)) (maybe ty)))

(defn- join-seq-head [a b]
  (cond (= a b) a
        (and (contains? #{'Vec ::Seq} a) (contains? #{'Vec ::Seq} b)) ::Seq
        :else 'List))

(defn- join-compound
  "join of two types neither of which holds the other, by their parts."
  [a b]
  (let [alike? (and (seq? a) (seq? b) (= (first a) (first b)) (= (count a) (count b)))]
    (cond (or (maybe-type? a) (maybe-type? b)) (maybe (join (bare a) (bare b)))
          (= '#{Nat Int} (hash-set a b)) 'Int
          (and alike? (contains? #{'Map ::HashMap 'Set ::HashSet 'Tuple ::Entry} (first a)))
          (cons (first a) (map join (rest a) (rest b)))
          (and (map-of? a) (map-of? b)) (list 'Map (join (nth a 1) (nth b 1)) (join (nth a 2) (nth b 2)))
          (and (set-of? a) (set-of? b)) (list 'Set (join (second a) (second b)))
          (and (tuple-type? a) (tuple-type? b) (= (count a) (count b))) (cons 'Tuple (map join (rest a) (rest b)))
          (and (seq-type? a) (seq-type? b))
          (list (join-seq-head (first a) (first b)) (join (second a) (second b)))
          :else 'Any)))

(defn join
  "The type of a value of a or of b."
  [a b]
  (cond (= a b) a
        (= 'None a) b
        (= 'None b) a
        (or (= 'Any a) (= 'Any b)) 'Any
        (= 'Nil a) (join-nil b)
        (= 'Nil b) (join-nil a)
        :else (join-compound a b)))

(defn join-all [tys] (reduce join 'None tys))

(defn plain
  "A context's type of a variable as one of these."
  [ty]
  (cond (nil? ty) 'Any
        (and (map? ty) (:writ/elems ty)) (list 'List (:writ/elems ty))
        :else ty))

(defn- seq-head-fits? [a b]
  (or (= a b) (= 'List b) (and (= 'Vec a) (= ::Seq b))))

(defn- compound-head-fits? [a b]
  (or (= a b)
      (and (contains? #{'List 'Vec ::Seq ::Ne} a)
           (contains? #{'List 'Vec ::Seq ::Ne} b)
           (seq-head-fits? a b))
      (contains? #{[::HashMap 'Map] [::HashSet 'Set] [::Entry 'Tuple]} [a b])))

(defn fits?
  "Is every value of type a one of type b?"
  [a b]
  (cond (or (= 'Any b) (= 'None a) (= a b) (and (= 'Nat a) (= 'Int b))) true
        (not (seq? b)) false
        (= 'Nil a) (contains? #{'List 'Maybe ::Ne} (first b))
        (maybe-type? b) (fits? (bare a) (second b))
        (not (seq? a)) false
        :else (and (= (count a) (count b))
                   (compound-head-fits? (first a) (first b))
                   (every? true? (map fits? (rest a) (rest b))))))

(defn fit?
  "Do the types as fit the types bs, one for one?"
  [as bs]
  (and (= (count as) (count bs)) (every? true? (map fits? as bs))))

(defn integer-type? [ty] (contains? '#{Nat Int None} ty))

(defn sequence?
  "Is a value of ty a sequence or nil?"
  [ty]
  (or (seq-type? (bare ty)) (contains? '#{Nil None} ty)))

(defn mapping?
  "Is a value of ty a map or nil?"
  [ty]
  (let [ty (bare ty)] (or (map? ty) (map-of? ty) (contains? '#{Nil None} ty))))

(defn unsorted-mapping?
  "Is a value of ty an unsorted map or nil?"
  [ty]
  (let [ty (bare ty)] (or (hash-map-of? ty) (contains? '#{Nil None} ty))))

(defn non-nil-unsorted-mapping?
  "Is a value of ty a non-nil unsorted map?"
  [ty]
  (or (hash-map-of? ty) (= 'None ty)))

(defn set-type?
  "Is a value of ty a set or nil?"
  [ty]
  (let [ty (bare ty)] (or (set-of? ty) (contains? '#{Nil None} ty))))

(defn unsorted-set?
  "Is a value of ty an unsorted set or nil?"
  [ty]
  (let [ty (bare ty)] (or (hash-set-of? ty) (contains? '#{Nil None} ty))))

(defn entry-type?
  "Is a value of ty a map entry?"
  [ty]
  (or (entry-of? ty) (= 'None ty)))

(defn collection? [ty] (or (sequence? ty) (mapping? ty) (set-type? ty)))

(defn data?
  "Is ty a tuple's type, or a data type of tenv?"
  [tenv ty]
  (or (tuple-type? ty)
      (let [h (if (seq? ty) (first ty) ty)]
        (and (symbol? h) (some? (:ctors (get tenv h)))))))

(defn scalar?
  "Is a value of ty one that holds no other?"
  [ty]
  (contains? '#{Nat Int Bool Keyword String Symbol Nil} (bare ty)))

(defn- subst-type [sub ty]
  (cond (symbol? ty) (get sub ty ty)
        (seq? ty) (apply list (map #(subst-type sub %) ty))
        :else ty))

(defn- data-fields-ok?
  "Does every constructor field of data type b satisfy pred under tenv?"
  [tenv b seen pred]
  (let [h (if (seq? b) (first b) b)
        args (when (seq? b) (rest b))
        d (when (symbol? h) (get tenv h))]
    (boolean
      (and (:ctors d)
           (= (count (:params d)) (count args))
           (let [sub (zipmap (:params d) args)
                 seen' (conj seen b)]
             (every? (fn [[_ info]]
                       (every? #(pred tenv (subst-type sub %) seen')
                               (:fields info)))
                     (:ctors d)))))))

(defn eq-safe?
  "Is every value of ty guaranteed never to throw when compared with =
  (recursively free of sorted collections, bare Map/Set/record/Any)?"
  ([tenv ty] (eq-safe? tenv ty #{}))
  ([tenv ty seen]
   (let [b (bare ty)]
     (cond (or (contains? '#{Nil None} b) (scalar? b)) true
           (hash-map-of? b) (and (eq-safe? tenv (nth b 1) seen)
                                 (eq-safe? tenv (nth b 2) seen))
           (or (hash-set-of? b) (seq-type? b)) (eq-safe? tenv (second b) seen)
           (tuple-type? b) (every? #(eq-safe? tenv % seen) (rest b))
           (contains? seen b) true
           (> (count seen) 16) false
           :else (data-fields-ok? tenv b seen eq-safe?)))))

(defn whole-type?
  "Is every value of ty strict (never holding an unrealized lazy sequence),
  so that once a call of type ty has returned, all its value holds has
  returned too?"
  ([tenv ty] (whole-type? tenv ty #{}))
  ([tenv ty seen]
   (let [b (bare ty)]
     (cond (or (contains? '#{Nil None} b) (scalar? b)) true
           (or (vec-type? b) (set-of? b)) (whole-type? tenv (second b) seen)
           (or (map-of? b) (entry-of? b)) (and (whole-type? tenv (nth b 1) seen)
                                               (whole-type? tenv (nth b 2) seen))
           (contains? seen b) true
           (> (count seen) 16) false
           :else (data-fields-ok? tenv b seen whole-type?)))))

(defn elem
  "The type of the elements of a value of ty."
  [ty]
  (let [ty (bare ty)]
    (cond (seq-type? ty) (second ty)
          (set-of? ty) (second ty)
          (contains? '#{Nil None} ty) 'None
          (map-of? ty) (list ::Entry (nth ty 1) (nth ty 2))
          (map? ty) (list ::Entry 'Any 'Any)
          :else 'Any)))
