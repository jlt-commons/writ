(ns writ.prove.returns.infer
  "The type of what a term gives where it returns (writ.prove.returns.types),
  by its form, the types of its variables, the facts, and the code of the
  fns it calls."
  (:require [writ.prove.returns.asking :as asking]
            [writ.prove.returns.types :as ty]
            [writ.prove.rewrite :as rw]
            [writ.prove.rewrite.known :as k]
            [writ.prove.term :as t :refer [head]]))

(declare type-of call-type fn-type)

(defn true-at?
  "Do the facts say term x is truthy?"
  [ctx x]
  (true? (rw/truthiness ctx (rw/normalize ctx x))))

;; --- data types, by their tags -------------------------------------------------

(defn- list-items
  "The terms of a literal sequence's elements e, nil when it is open."
  [e]
  (case (head e)
    :enil []
    :econs (some->> (list-items (nth e 2)) (cons (nth e 1)))
    nil))

(defn seq-items
  "The element terms of a literal sequence term x (nil, [:sq ...], vector or
  list call), or nil when x is open."
  [x]
  (case (head x)
    :nil []
    :sq (some-> (list-items (second x)) vec)
    :call (when (contains? '#{vector list} (second x)) (subvec x 2))
    nil))

(defn- constructed-type
  "The data type of which a literal sequence with these items is a value."
  [ctx items]
  (let [[tag & fields] items]
    (when (= :lit (head tag))
      (first (for [[nm d] (:tenv ctx) :when (empty? (:params d))
                   [c info] (:ctors d)
                   :when (and (= (second tag) (keyword (str c)))
                              (ty/fit? (map #(type-of ctx %) fields) (map ty/plain (:fields info))))]
               nm)))))

(defn- tags-left
  "[ctors tags]: the constructors of x's data type, and the tags the facts
  leave its value; nil when it is of none."
  [ctx x]
  (let [nm (type-of ctx x)
        ctors (when (symbol? nm) (:ctors (get (:tenv ctx) nm)))]
    (when (seq ctors)
      (let [x (rw/normalize ctx x)
            says (into {} (for [c (keys ctors) :let [tag (keyword (str c))]]
                            [tag (rw/truthiness ctx (rw/normalize ctx [:call '= [:call 'first x] [:lit tag]]))]))
            is (filter (comp true? says) (keys says))]
        [ctors (set (if (seq is) is (remove (comp false? says) (keys says))))]))))

(defn field-type
  "The type of field k, from 1, of x, a value of a data type, when the
  facts leave it one constructor."
  [ctx x k]
  (when-let [[ctors tags] (tags-left ctx x)]
    (when (= 1 (count tags))
      (some (fn [[c info]]
              (when (contains? tags (keyword (str c)))
                (some-> (nth (:fields info) (dec k) nil) ty/plain)))
            ctors))))

(defn- tag-test
  "[x tag] when test c is whether x's first element is tag."
  [c]
  (when (and (= :call (head c)) (= '= (second c)) (= 4 (count c)))
    (let [first-of? #(and (= :call (head %)) (= 'first (second %)))
          tag? #(and (= :lit (head %)) (keyword? (second %)))
          [_ _ a b] c]
      (cond (and (first-of? a) (tag? b)) [(nth a 2) (second b)]
            (and (first-of? b) (tag? a)) [(nth b 2) (second a)]))))

(defn- decide
  "Whether test c, normalised, is truthy, by the facts, or by the tags its
  value may have; nil when that is open."
  [ctx c]
  (let [v (rw/truthiness ctx c)
        [x tag] (when (nil? v) (tag-test c))]
    (if-let [[_ tags] (when x (tags-left ctx x))]
      (cond (not (contains? tags tag)) false
            (= 1 (count tags)) true)
      v)))

(defn ways
  "[[ctx truth] ...]: the ways test c, normalised, may come out, each with
  the facts of its way.  A test that throws has none."
  [ctx c]
  (let [v (when-not (= :bottom (head c)) (decide ctx c))]
    (cond (= :bottom (head c)) []
          (some? v) [[ctx v]]
          (= 'None (type-of ctx c)) []
          (= :if (head c))
          (vec (for [[then truth] (ways ctx (nth c 1))
                     way (ways then (rw/normalize then (nth c (if truth 2 3))))]
                 way))
          :else [[(rw/assume ctx c true) true] [(rw/assume ctx c false) false]])))

;; --- core fns --------------------------------------------------------------------
;; An entry gives the type of a call from its context, its arguments and
;; their types.

(defn- numbers [ctx _ tys]
  (cond (every? #(= 'Nat %) tys) 'Nat
        (every? ty/integer-type? tys) 'Int
        :else 'Any))

(defn- integers [_ _ tys] (if (every? ty/integer-type? tys) 'Int 'Any))

(defn- non-empty? [ctx x]
  (or (true-at? ctx [:call 'seq x])
      (let [ty (type-of ctx x)] (and (seq? ty) (= ::ty/Ne (first ty)) (true-at? ctx x)))))

(defn- some-elem
  "The type of an element of x, or of nil where it may have none."
  [ctx x ty]
  (if (non-empty? ctx x) (ty/elem ty) (ty/join 'Nil (ty/elem ty))))

(defn- applied-to
  "The type of what the fn of a call gives an element of its collection."
  [ctx [f] [_ coll]]
  (fn-type ctx f [(ty/elem coll)]))

(defn- vec-of [ty] (list 'Vec ty))
(defn- seq-of [ty] (list ::ty/Seq ty))

(defn- first-type [ctx [x] [ty]]
  (if (ty/collection? ty)
    (some-elem ctx x ty)
    (or (k/term-type ctx [:call 'nth x [:lit 0]])
        (cond (ty/tuple-type? ty) (second ty)
              (ty/data? (:tenv ctx) ty) 'Keyword)
        'Any)))

(defn- second-type [ctx [x] [ty]]
  (if (ty/collection? ty)
    (ty/join 'Nil (ty/elem ty))
    (or (k/term-type ctx [:call 'nth x [:lit 1]])
        (when (and (ty/tuple-type? ty) (< 2 (count ty))) (nth ty 2))
        (field-type ctx x 1)
        'Any)))

(defn- last-type [ctx [x] [ty]]
  (if (ty/collection? ty) (some-elem ctx x ty) 'Any))

(defn- part-type
  "The type of element i of x, a tuple or a value of a data type."
  [ctx x i ty]
  (or (k/term-type ctx [:call 'nth x i])
      (when (t/int-lit? i)
        (let [i (second i)]
          (cond (ty/tuple-type? ty) (when (< -1 i (dec (count ty))) (nth ty (inc i)))
                (pos? i) (field-type ctx x i))))
      'Any))

(defn- nth-type [ctx [x i default] [ty]]
  (cond (not (ty/seq-type? ty)) (part-type ctx x i ty)
        default (ty/join (ty/elem ty) (type-of ctx default))
        ;; nil has a nil at every index
        (or (contains? #{'Vec ::ty/Seq} (first ty)) (non-empty? ctx x)) (ty/elem ty)
        :else (ty/join 'Nil (ty/elem ty))))

(defn- get-type [ctx [m k default] [ty]]
  (cond (and (map? ty) (= :lit (head k)) (contains? ty (second k))) (get ty (second k))
        (= 'Nil ty) (if default (type-of ctx default) 'Nil)
        (ty/map-of? (ty/bare ty))
        (let [v (nth (ty/bare ty) 2)]
          (cond default (ty/join v (type-of ctx default))
                (and (ty/map-of? ty) (true-at? ctx [:call 'contains? m k])) v
                :else (ty/join 'Nil v)))
        (ty/set-of? (ty/bare ty))
        (let [e (second (ty/bare ty))]
          (if default (ty/join e (type-of ctx default)) (ty/join 'Nil e)))
        :else 'Any))

(defn- get-in-step
  "One step of get-in along key k from [cur missed?]; nil when open."
  [[cur missed?] k]
  (let [b (ty/bare cur)]
    (cond (or (= 'None cur) (= 'Nil b)) ['None true]
          (and (map? b) (= :lit (head k)) (contains? b (second k)))
          [(get b (second k)) (or missed? (ty/maybe-type? cur))]
          (ty/map-of? b) [(nth b 2) true]
          :else nil)))

(defn- get-in-type [ctx [_ ks default] [m-ty]]
  (let [path (seq-items ks)]
    (cond (nil? path) 'Any
          (empty? path) m-ty
          :else
          (if-let [[cur missed?] (reduce #(or (get-in-step %1 %2) (reduced nil)) [m-ty false] path)]
            (if missed? (ty/join cur (if default (type-of ctx default) 'Nil)) cur)
            'Any))))

(def ^:private empty-map (list ::ty/HashMap 'None 'None))
(def ^:private any-hash-map (list ::ty/HashMap 'Any 'Any))
(def ^:private any-map '(Map Any Any))

(defn- with-entries
  "The type of a map of type m with entries of types kvs, key and value in
  turn, put in it."
  [m kvs]
  (reduce (fn [[h k v] [k2 v2]] (list h (ty/join k k2) (ty/join v v2))) m (partition 2 kvs)))

(defn- assoc-one
  "The type of (assoc m k v) when m has type m-ty and k, v have k-ty, v-ty."
  [m-ty k k-ty v-ty]
  (let [b (ty/bare m-ty)]
    (cond (map? m-ty) (if (and (= :lit (head k)) (contains? m-ty (second k)) (ty/fits? v-ty (get m-ty (second k))))
                        m-ty any-map)
          (map? b) any-map
          (ty/map-of? b) (with-entries b [k-ty v-ty])
          (= 'Nil b) (with-entries empty-map [k-ty v-ty])
          :else 'Any)))

(defn- assoc-type [ctx [_ & kvs] [ty & tys]]
  (let [b (ty/bare ty)
        kept? (fn [[k v]] (and (= :lit (head k)) (contains? ty (second k))
                               (ty/fits? (type-of ctx v) (get ty (second k)))))]
    (cond (not (and (seq tys) (even? (count tys)))) 'Any
          (map? ty) (if (every? kept? (partition 2 kvs)) ty any-map)
          (map? b) any-map
          (ty/map-of? b) (with-entries b tys)
          (= 'Nil b) (with-entries empty-map tys)
          :else 'Any)))

(defn- update-type [ctx [m k f & _ :as args] [m-ty k-ty _ & more-tys]]
  (if (and (<= 3 (count args)) (ty/mapping? m-ty))
    (assoc-one m-ty k k-ty (fn-type ctx f (into [(call-type ctx 'get [m k])] more-tys)))
    'Any))

(defn- assoc-in-type [ctx [_ ks v] [m-ty _ v-ty]]
  (if (ty/mapping? m-ty)
    (let [path (seq-items ks)]
      (if (= 1 (count path))
        (assoc-one m-ty (first path) (type-of ctx (first path)) v-ty)
        (if (ty/unsorted-mapping? m-ty) any-hash-map any-map)))
    'Any))

(defn- update-in-type [ctx [m ks f & _ :as args] [m-ty _ _ & more-tys]]
  (if (and (<= 3 (count args)) (ty/mapping? m-ty))
    (let [path (seq-items ks)]
      (if (= 1 (count path))
        (let [k (first path)]
          (assoc-one m-ty k (type-of ctx k) (fn-type ctx f (into [(call-type ctx 'get [m k])] more-tys))))
        (if (ty/unsorted-mapping? m-ty) any-hash-map any-map)))
    'Any))

(defn- dissoc-type [_ _ [ty]]
  (cond (or (= 'Nil ty) (ty/map-of? (ty/bare ty))) ty
        (map? ty) any-map
        :else 'Any))

(defn- disj-type [_ args [ty]]
  (cond (= 1 (count args)) ty
        (or (= 'Nil ty) (ty/set-of? (ty/bare ty))) ty
        :else 'Any))

(defn- unsorted-merge? [m-tys]
  (or (every? ty/unsorted-mapping? m-tys)
      (and (seq m-tys) (ty/non-nil-unsorted-mapping? (first m-tys))
           (every? ty/mapping? (rest m-tys)))))

(defn- merge-type [_ _ tys]
  (let [unsorted? (unsorted-merge? tys)
        tys (map #(if (map? %) any-map %) tys)
        maps (remove #(= 'Nil %) (map ty/bare tys))]
    (cond (not (every? ty/map-of? maps)) 'Any
          ;; nil merged with nil, or with nothing, is nil
          (empty? maps) 'Nil
          :else
          (let [joined (ty/join-all maps)
                res (if unsorted? (list ::ty/HashMap (nth joined 1) (nth joined 2)) joined)]
            (if (some ty/map-of? tys) res (ty/maybe res))))))

(defn- map-val-type [ty]
  (let [b (ty/bare ty)]
    (cond (contains? '#{Nil None} b) 'None
          (ty/map-of? b) (nth b 2)
          :else 'Any)))

(defn merge-with-val-type
  "The widened value type of merging unsorted maps of types m-tys
  left-to-right with f under ctx, or 'Any when any map may be sorted
  (nil when on-merge is given and returns falsy or any map may be sorted)."
  ([ctx f m-tys] (merge-with-val-type ctx f m-tys nil))
  ([ctx f m-tys on-merge]
   (if-not (every? ty/unsorted-mapping? m-tys)
     (when-not on-merge 'Any)
     (loop [acc (map-val-type (first m-tys)), [m-ty & more] (rest m-tys)]
       (if-not m-ty
         acc
         (let [v2 (map-val-type m-ty)]
           (cond (or (= 'None acc) (= 'None v2)) (recur (ty/join acc v2) more)
                 (and on-merge (not (on-merge acc v2))) nil
                 :else (recur (ty/join (ty/join acc v2) (fn-type ctx f [acc v2])) more))))))))

(defn- merge-with-type [ctx [f & _ :as args] [_ & m-tys]]
  (cond (zero? (count args)) 'Any
        (= 1 (count args)) 'Nil
        (= 2 (count args)) (if (ty/mapping? (first m-tys)) (first m-tys) 'Any)
        (not (every? ty/mapping? m-tys)) 'Any
        :else
        (let [unsorted? (unsorted-merge? m-tys)
              maps (remove #(contains? '#{Nil None} %) (map #(let [b (ty/bare %)] (if (map? b) any-map b)) m-tys))]
          (if (empty? maps)
            'Nil
            (let [k-ty (ty/join-all (map second maps))
                  v-ty (merge-with-val-type ctx f m-tys)
                  res (list (if unsorted? ::ty/HashMap 'Map) k-ty v-ty)]
              (if (some #(or (ty/map-of? %) (map? %)) m-tys) res (ty/maybe res)))))))

(defn- entries-type
  "The type of keys, i 1, or vals, i 2."
  [i]
  (fn [_ _ [ty]] (list 'List (if (ty/map-of? ty) (nth ty i) 'Any))))

(defn- range-type [_ args [lo :as tys]]
  (seq-of (cond (not (every? ty/integer-type? tys)) 'Any
                (or (= 1 (count args)) (= 'Nat lo)) 'Nat
                :else 'Int)))

(defn- conj-map-type [ty tys]
  (let [h (first ty)]
    (reduce (fn [[_ k v] e]
              (let [eb (ty/bare e)]
                (cond (contains? '#{Nil None} eb) (list h k v)
                      (or (ty/entry-of? eb) (ty/map-of? eb))
                      (list h (ty/join k (nth eb 1)) (ty/join v (nth eb 2)))
                      :else (list h 'Any 'Any))))
            ty tys)))

(defn- conj-type [_ args [ty & tys]]
  (cond (= 1 (count args)) ty
        (ty/vec-type? ty) (vec-of (ty/join-all (cons (second ty) tys)))
        (ty/seq-type? ty) (seq-of (ty/join-all (cons (second ty) tys)))
        (= 'Nil ty) (seq-of (ty/join-all tys))
        (ty/set-of? ty) (list (first ty) (ty/join-all (cons (second ty) tys)))
        (ty/map-of? ty) (conj-map-type ty tys)
        :else 'Any))

(defn- xform-elem
  "The element type produced by transducer xf given input element type e."
  [ctx xf e]
  (if (= :call (head xf))
    (let [[_ f & args] xf]
      (case f
        map (if (= 1 (count args)) (fn-type ctx (first args) [e]) 'Any)
        (filter remove take drop) (if (= 1 (count args)) e 'Any)
        distinct (if (empty? args) e 'Any)
        keep (if (= 1 (count args))
               (let [r (fn-type ctx (first args) [e])] (if (= 'Nil r) 'None (ty/bare r)))
               'Any)
        map-indexed (if (= 1 (count args)) (fn-type ctx (first args) ['Nat e]) 'Any)
        mapcat (if (= 1 (count args)) (ty/elem (fn-type ctx (first args) [e])) 'Any)
        comp (reduce #(xform-elem ctx %2 %1) e args)
        'Any))
    'Any))

(defn- into-type [ctx args tys]
  (case (count args)
    0 '(Vec None)
    1 (first tys)
    (2 3)
    (let [to-ty (first tys)
          from-e (ty/elem (peek tys))
          e (if (= 3 (count args)) (xform-elem ctx (second args) from-e) from-e)]
      (cond (ty/vec-type? to-ty) (vec-of (ty/join (second to-ty) e))
            (or (ty/seq-type? to-ty) (= 'Nil to-ty)) (list 'List (ty/join (ty/elem to-ty) e))
            (ty/set-of? to-ty) (list (first to-ty) (ty/join (second to-ty) e))
            (ty/map-of? to-ty)
            (let [h (first to-ty)
                  eb (ty/bare e)]
              (cond (contains? '#{Nil None} eb) to-ty
                    (or (ty/entry-of? eb) (ty/map-of? eb))
                    (list h (ty/join (nth to-ty 1) (nth eb 1)) (ty/join (nth to-ty 2) (nth eb 2)))
                    :else (list h 'Any 'Any)))
            (map? to-ty) any-map
            :else 'Any))
    'Any))

(defn- keyword-type [_ args [ty]]
  (case (count args)
    1 (cond (contains? '#{Keyword String Symbol} ty) 'Keyword
            (= 'Nil ty) 'Nil
            :else '(Maybe Keyword))
    2 'Keyword
    'Any))

(defn- entry-part [i]
  (fn [_ _ [ty]] (if (ty/entry-of? ty) (nth ty i) 'Any)))

(defn- apply-type [_ args [_ ty]]
  (let [e (ty/elem ty)]
    (cond (not (and (= 2 (count args)) (contains? '#{[:cfn +] [:cfn *] [:cfn max] [:cfn min]} (first args))
                    (ty/integer-type? e)))
          'Any
          (= 'Int e) 'Int
          :else 'Nat)))

(defn- some-type [ctx [f :as args] tys]
  (ty/join 'Nil (if (and (= :call (head f)) (= 'hash-set (second f)))
                  (ty/join-all (map #(type-of ctx %) (drop 2 f)))
                  (applied-to ctx args tys))))

(defn- reduce-type
  "The accumulator's type: what it starts as, joined with what the fn
  makes of that, until it grows no more."
  [ctx [f _ coll :as args] [_ init]]
  (if (= 3 (count args))
    (loop [acc init, n 0]
      (let [next-acc (ty/join acc (fn-type ctx f [acc (ty/elem (type-of ctx coll))]))]
        (cond (= next-acc acc) acc
              (< n 4) (recur next-acc (inc n))
              :else 'Any)))
    'Any))

(defn- same-type
  "A table giving each of fs the entry."
  [fs entry]
  (zipmap fs (repeat entry)))

(def ^:private core-types
  (merge
    (same-type '[= not= writ.prove.term/same < <= > >= not nil? some? empty? pos? neg? zero? even? odd?
                 every? not-any? contains? boolean integer? keyword? string? true? false?]
               (constantly 'Bool))
    (same-type '[+ * max min inc] numbers)
    (same-type '[- dec quot rem mod bit-shift-left bit-shift-right] integers)
    (same-type '[filter remove take drop] (fn [_ args [_ ty]] (if (= 2 (count args)) (seq-of (ty/elem ty)) 'Any)))
    (same-type '[vec subvec] (fn [_ _ [ty]] (vec-of (ty/elem ty))))
    (same-type '[rest reverse sort] (fn [_ _ [ty]] (seq-of (ty/elem ty))))
    (same-type '[seq next] (fn [_ _ [ty]] (list ::ty/Ne (ty/elem ty))))
    (same-type '[map keep] (fn [ctx args tys] (if (= 2 (count args)) (seq-of (applied-to ctx args tys)) 'Any)))
    (same-type '[hash-map array-map] (fn [_ _ tys] (with-entries empty-map tys)))
    {'count (constantly 'Nat)
     'str (constantly 'String)
     'name (constantly 'String)
     'keyword keyword-type
     'vector (fn [_ _ tys] (vec-of (ty/join-all tys)))
     'list (fn [_ _ tys] (seq-of (ty/join-all tys)))
     'mapv (fn [ctx args tys] (if (= 2 (count args)) (vec-of (applied-to ctx args tys)) 'Any))
     'filterv (fn [_ args [_ ty]] (if (= 2 (count args)) (vec-of (ty/elem ty)) 'Any))
     'distinct (fn [_ args [ty]] (if (= 1 (count args)) (seq-of (ty/elem ty)) 'Any))
     'butlast (fn [_ _ [ty]] (list 'List (ty/elem ty)))
     'hash-set (fn [_ _ tys] (list ::ty/HashSet (ty/join-all tys)))
     'set (fn [ctx _ [ty]]
            (let [h (if (or (ty/sequence? ty) (ty/mapping? ty) (ty/unsorted-set? ty)
                            (= 'String ty) (ty/data? (:tenv ctx) ty))
                      ::ty/HashSet 'Set)]
              (list h (ty/elem ty))))
     'disj disj-type
     'mapcat (fn [ctx args tys] (if (= 2 (count args)) (seq-of (ty/elem (applied-to ctx args tys))) 'Any))
     'map-indexed (fn [ctx args [_ ty]]
                    (if (= 2 (count args)) (seq-of (fn-type ctx (first args) ['Nat (ty/elem ty)])) 'Any))
     'sort-by (fn [_ args tys] (if (<= 2 (count args) 3) (seq-of (ty/elem (peek tys))) 'Any))
     'cons (fn [_ _ [x ty]] (seq-of (ty/join x (ty/elem ty))))
     'concat (fn [_ _ tys] (seq-of (ty/join-all (map ty/elem tys))))
     'conj conj-type
     'into into-type
     'range range-type
     'repeat (fn [_ _ [_ ty]] (seq-of ty))
     'first first-type, 'second second-type, 'last last-type, 'nth nth-type
     'get get-type, 'get-in get-in-type
     'assoc assoc-type, 'assoc-in assoc-in-type
     'update update-type, 'update-in update-in-type
     'dissoc dissoc-type, 'merge merge-type, 'merge-with merge-with-type
     'zipmap (fn [_ _ [ks vs]] (list ::ty/HashMap (ty/elem ks) (ty/elem vs)))
     'keys (entries-type 1), 'vals (entries-type 2)
     'key (entry-part 1), 'val (entry-part 2)
     'comp (fn [_ args [ty]] (if (= 1 (count args)) ty 'Any))
     'identity (fn [_ _ [ty]] ty)
     'apply apply-type, 'some some-type, 'reduce reduce-type
     'writ.prove.term/strict (fn [_ _ tys] (last tys))}))

(defn call-type
  "The type of a call of clojure.core's f."
  [ctx f args]
  (let [tys (mapv #(if (contains? #{:fn :cfn :dfn} (head %)) 'Any (type-of ctx %)) args)
        entry (get core-types f)]
    (cond (some #{'None} tys) 'None
          entry (entry ctx (vec args) tys)
          :else 'Any)))

;; --- calls of the code's fns -----------------------------------------------------

(defn fn-type
  "The type of what f, a fn as a term, gives arguments of types tys."
  [ctx f tys]
  (let [vars (asking/fresh-vars ctx (count tys))
        ctx (asking/under ctx vars tys)]
    (cond (some #{'None} tys) 'None
          (= :cfn (head f)) (call-type ctx (second f) vars)
          (= :dfn (head f)) (type-of ctx (into [:app (second f)] vars))
          (and (= :fn (head f)) (= (count (second f)) (count tys)))
          (type-of ctx (t/subst (nth f 2) (zipmap (second f) vars)))
          (and (= :lit (head f)) (keyword? (second f)) (<= 1 (count tys) 2))
          (call-type ctx 'get (into [(first vars) f] (rest vars)))
          (and (= :call (head f)) (= 'hash-set (second f)) (= 1 (count tys)))
          (ty/join 'Nil (ty/join-all (map #(type-of ctx %) (drop 2 f))))
          (and (= :call (head f)) (= 'complement (second f)) (= 3 (count f))) 'Bool
          (and (= :call (head f)) (= 'comp (second f)))
          (let [fs (subvec f 2)]
            (if (empty? fs)
              (if (= 1 (count tys)) (first tys) 'Any)
              (reduce (fn [ty g] (fn-type ctx g [ty])) (fn-type ctx (peek fs) tys) (rseq (pop fs)))))
          :else 'Any)))

(defn- body-type
  "The type of f's body, its parameters vars of types tys.  A call of f at
  those types is taken to have the type found so far, from None on, until
  the body's is no wider."
  [ctx f tys vars]
  (let [{:keys [params body]} (get-in ctx [:defs f])
        body (t/subst body (zipmap params vars))]
    (loop [ty 'None, n 0]
      (let [wider (ty/join ty (type-of (assoc-in ctx [:asking :typing [f tys]] ty) body))]
        (cond (= ty wider) ty
              (< n 5) (recur wider (inc n))
              :else 'Any)))))

(def ^:private deepest-typing
  "How many calls may be under way as one is typed."
  5)

(defn- code-type
  "The type of what f gives arguments of types tys, by its code."
  [ctx f tys]
  (let [{:keys [params body] :as d} (get-in ctx [:defs f])
        typing (get-in ctx [:asking :typing])]
    (cond
      (or (nil? body) (not= (count params) (count tys)) (not (ty/vector-params-ok? d tys))) 'Any
      ;; an argument that never returns: nor does the call
      (some #{'None} tys) 'None
      (contains? typing [f tys]) (do (asking/lean! ctx [f tys]) (get typing [f tys]))
      (> (count typing) deepest-typing) (do (asking/lean! ctx :deep) 'Any)
      :else (asking/ask-body ctx {:q [:type f tys] :tys tys :under-way typing :own [f tys] :otherwise 'Any}
                             (fn [ctx vars] (body-type ctx f tys vars))))))

(defn- app-type
  "The type of a call of the code's f: its declared one, when its code is
  proved, or it is assumed, to give that at arguments of the types it
  declares; else by its code."
  [ctx f args]
  (let [tys (mapv #(type-of ctx %) args)
        declared (get-in ctx [:ret-types f])
        params (get-in ctx [:sig-params f])]
    (if (and declared params (ty/fit? tys (map ty/plain params)))
      (do (asking/uses! ctx f) declared)
      (code-type ctx f tys))))

;; --- terms -----------------------------------------------------------------------

(defn- elems-type [ctx e]
  (case (head e)
    :enil 'None
    :econs (ty/join (type-of ctx (nth e 1)) (elems-type ctx (nth e 2)))
    :eapp (ty/join (elems-type ctx (nth e 1)) (elems-type ctx (nth e 2)))
    :elems (ty/elem (type-of ctx (second e)))
    (or (when (symbol? e) (:writ/elems (get-in ctx [:types e]))) 'Any)))

(defn- literal-type [v]
  (cond (integer? v) (if (neg? v) 'Int 'Nat)
        (boolean? v) 'Bool
        (keyword? v) 'Keyword
        (string? v) 'String
        (symbol? v) 'Symbol
        (nil? v) 'Nil
        :else 'Any))

(defn- if-type [ctx [_ c then else]]
  (ty/join-all (for [[ctx truth] (ways ctx (rw/normalize ctx c))]
                 (type-of ctx (if truth then else)))))

(defn- form-type
  "The type x's form gives it."
  [ctx x]
  (if (symbol? x)
    (ty/plain (get-in ctx [:types x]))
    (case (head x)
      :lit (literal-type (second x))
      :nil 'Nil
      :sq (or (when (= :vector (t/sq-kind x))
                (when-let [items (list-items (second x))] (constructed-type ctx items)))
              (if (= :vector (t/sq-kind x))
                (vec-of (elems-type ctx (second x)))
                (seq-of (elems-type ctx (second x)))))
      :lin (if (every? #(ty/integer-type? (type-of ctx (first %))) (nth x 2)) 'Int 'Any)
      (:le :ieq) 'Bool
      :if (if-type ctx x)
      :bottom 'None
      :call (call-type ctx (second x) (subvec x 2))
      :app (app-type ctx (second x) (subvec x 2))
      :ap (fn-type ctx (second x) (mapv #(type-of ctx %) (subvec x 2)))
      'Any)))

(defn- known-type
  "The type the rewriter knows x to have, where its form gives none."
  [ctx x]
  (ty/plain (or (when-not (= :if (head x)) (k/term-type ctx x))
                (when (k/int-term? ctx x) 'Int))))

(defn- not-nil? [ctx x]
  (some #(true-at? ctx %) [x [:call 'some? x] [:call 'not [:call 'nil? x]] [:call 'not [:call '= x t/tnil]]]))

(defn- natural?
  "Do the facts say that x, an integer, is not negative?  Either at once,
  or as n - 1 is where n is natural and not 0."
  [ctx x]
  (or (true-at? ctx [:call '<= [:lit 0] x])
      (let [above [:call 'inc x]]
        (and (true-at? ctx [:call '<= [:lit 0] above])
             (true-at? ctx [:call 'not [:call '= above [:lit 0]]])))))

(defn- narrowed
  "Type ty of x, by what the facts say of x."
  [ctx x ty]
  (let [says? (fn [& preds] (some #(true-at? ctx [:call % x]) preds))]
    (cond (= 'Int ty) (if (natural? ctx x) 'Nat 'Int)
          (and (ty/seq-type? ty) (not (ty/vec-type? ty)) (says? 'vector?)) (vec-of (ty/elem ty))
          (not= 'Any ty) ty
          (says? 'vector?) '(Vec Any)
          (says? 'sequential?) (list ::ty/Seq 'Any)
          (says? 'map?) any-map
          (says? 'set?) '(Set Any)
          (says? 'integer?) (if (natural? ctx x) 'Nat 'Int)
          :else 'Any)))

(defn type-of
  "The type of what x gives where it returns."
  [ctx x]
  (let [ty (form-type ctx x)
        ty (if (= 'Any ty) (known-type ctx x) ty)
        ty (if (and (ty/maybe-type? ty) (not-nil? ctx x)) (second ty) ty)]
    (narrowed ctx x ty)))
