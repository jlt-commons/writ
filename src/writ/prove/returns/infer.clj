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
      (let [ty (type-of ctx x)] (and (seq? ty) (= 'Ne (first ty)) (true-at? ctx x)))))

(defn- some-elem
  "The type of an element of x, or of nil where it may have none."
  [ctx x ty]
  (if (non-empty? ctx x) (ty/elem ty) (ty/join 'Nil (ty/elem ty))))

(defn- applied-to
  "The type of what the fn of a call gives an element of its collection."
  [ctx [f] [_ coll]]
  (fn-type ctx f [(ty/elem coll)]))

(defn- vec-of [ty] (list 'Vec ty))

(defn- first-type [ctx [x] [ty]]
  (if (ty/sequence? ty)
    (some-elem ctx x ty)
    (or (k/term-type ctx [:call 'nth x [:lit 0]])
        (cond (ty/tuple-type? ty) (second ty)
              (ty/data? (:tenv ctx) ty) 'Keyword)
        'Any)))

(defn- second-type [ctx [x] [ty]]
  (if (ty/seq-type? ty)
    (ty/join 'Nil (ty/elem ty))
    (or (k/term-type ctx [:call 'nth x [:lit 1]]) (field-type ctx x 1) 'Any)))

(defn- last-type [ctx [x] [ty]]
  (if (ty/sequence? ty) (some-elem ctx x ty) 'Any))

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
        (or (= 'Vec (first ty)) (non-empty? ctx x)) (ty/elem ty)
        :else (ty/join 'Nil (ty/elem ty))))

(defn- get-type [ctx [m k default] [ty]]
  (cond (and (map? ty) (= :lit (head k)) (contains? ty (second k))) (get ty (second k))
        (not (ty/map-of? ty)) 'Any
        default (ty/join (nth ty 2) (type-of ctx default))
        (true-at? ctx [:call 'contains? m k]) (nth ty 2)
        :else (ty/join 'Nil (nth ty 2))))

(def ^:private empty-map '(Map None None))
(def ^:private any-map '(Map Any Any))

(defn- with-entries
  "The type of a map of type m with entries of types kvs, key and value in
  turn, put in it."
  [m kvs]
  (reduce (fn [[_ k v] [k2 v2]] (list 'Map (ty/join k k2) (ty/join v v2))) m (partition 2 kvs)))

(defn- assoc-type [ctx [_ & kvs] [ty & tys]]
  (let [kept? (fn [[k v]] (and (= :lit (head k)) (contains? ty (second k))
                               (ty/fits? (type-of ctx v) (get ty (second k)))))]
    (cond (map? ty) (if (every? kept? (partition 2 kvs)) ty any-map)
          (ty/map-of? ty) (with-entries ty tys)
          (= 'Nil ty) (with-entries empty-map tys)
          :else 'Any)))

(defn- dissoc-type [_ _ [ty]]
  (cond (or (= 'Nil ty) (ty/map-of? ty)) ty
        (map? ty) any-map
        :else 'Any))

(defn- merge-type [_ _ tys]
  (let [tys (map #(if (map? %) any-map %) tys)
        maps (remove #(= 'Nil %) (map ty/bare tys))]
    (cond (not (every? ty/map-of? maps)) 'Any
          ;; nil merged with nil, or with nothing, is nil
          (empty? maps) 'Nil
          (some ty/map-of? tys) (ty/join-all maps)
          :else (ty/maybe (ty/join-all maps)))))

(defn- entries-type
  "The type of keys, i 1, or vals, i 2."
  [i]
  (fn [_ _ [ty]] (list 'List (if (ty/map-of? ty) (nth ty i) 'Any))))

(defn- range-type [_ args [lo :as tys]]
  (vec-of (cond (not (every? ty/integer-type? tys)) 'Any
                (or (= 1 (count args)) (= 'Nat lo)) 'Nat
                :else 'Int)))

(defn- conj-type [_ _ [ty & tys]]
  (if (ty/seq-type? ty) (vec-of (ty/join-all (cons (second ty) tys))) 'Any))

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
    (same-type '[- dec quot rem mod] integers)
    (same-type '[list vector] (fn [_ _ tys] (vec-of (ty/join-all tys))))
    (same-type '[filter filterv remove take drop] (fn [_ _ [_ ty]] (vec-of (ty/elem ty))))
    (same-type '[vec rest reverse distinct sort] (fn [_ _ [ty]] (vec-of (ty/elem ty))))
    (same-type '[seq next] (fn [_ _ [ty]] (list 'Ne (ty/elem ty))))
    (same-type '[map mapv keep] (fn [ctx args tys] (vec-of (applied-to ctx args tys))))
    (same-type '[hash-map array-map] (fn [_ _ tys] (with-entries empty-map tys)))
    {'count (constantly 'Nat)
     'str (constantly 'String)
     'mapcat (fn [ctx args tys] (vec-of (ty/elem (applied-to ctx args tys))))
     'cons (fn [_ _ [x ty]] (vec-of (ty/join x (ty/elem ty))))
     'concat (fn [_ _ tys] (vec-of (ty/join-all (map ty/elem tys))))
     'conj conj-type
     'range range-type
     'repeat (fn [_ _ [_ ty]] (vec-of ty))
     'first first-type, 'second second-type, 'last last-type, 'nth nth-type
     'get get-type, 'assoc assoc-type, 'dissoc dissoc-type, 'merge merge-type
     'keys (entries-type 1), 'vals (entries-type 2)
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
  (let [{:keys [params body]} (get-in ctx [:defs f])
        typing (get-in ctx [:asking :typing])]
    (cond
      (or (nil? body) (not= (count params) (count tys))) 'Any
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
      :sq (or (when-let [items (list-items (second x))] (constructed-type ctx items))
              (vec-of (elems-type ctx (second x))))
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
          (not= 'Any ty) ty
          (says? 'sequential? 'vector?) '(Vec Any)
          (says? 'map?) any-map
          (says? 'integer?) (if (natural? ctx x) 'Nat 'Int)
          :else 'Any)))

(defn type-of
  "The type of what x gives where it returns."
  [ctx x]
  (let [ty (form-type ctx x)
        ty (if (= 'Any ty) (known-type ctx x) ty)
        ty (if (and (ty/maybe-type? ty) (not-nil? ctx x)) (second ty) ty)]
    (narrowed ctx x ty)))
