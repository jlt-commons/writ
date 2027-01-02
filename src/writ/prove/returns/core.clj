(ns writ.prove.returns.core
  "At which arguments a clojure.core fn returns, value and all it holds,
  its arguments having returned with all they hold.

  An entry answers for a call from its arguments, their types, its context
  and fn-returns?, which says whether a fn it is given returns at
  arguments of some types.  A fn with no entry is not known to return.
  Every entry is held to clojure.core by the fuzz of
  test/writ/prove_returns_fuzz_test.clj, which fails when it accepts no
  use of one."
  (:require [writ.prove.returns.infer :as infer :refer [true-at? type-of]]
            [writ.prove.returns.types :as ty]
            [writ.prove.rewrite.known :as k]
            [writ.prove.term :as t :refer [head]]))

(defn- arity [& ns]
  (fn [{:keys [args]}] (boolean (some #{(count args)} ns))))

(def ^:private any-arguments (constantly true))

(defn- both [& tests] (fn [call] (every? #(% call) tests)))

(defn- integers? [{:keys [tys]}] (every? ty/integer-type? tys))
(defn- some-argument? [{:keys [args]}] (pos? (count args)))

(defn- argument
  "A test that argument i is of a type test holds of."
  [i test]
  (fn [{:keys [tys]}] (boolean (test (nth tys i 'Any)))))

(defn- nonzero-divisor? [{:keys [ctx args]}]
  (let [d (second args)]
    (or (and (t/int-lit? d) (not= [:lit 0] d))
        (true-at? ctx [:call 'not [:call '= d [:lit 0]]]))))

(defn- readable-type?
  "Is a value of ty a collection, a tuple, a value of a data type or a
  string: what seq takes?"
  [ctx ty]
  (or (ty/collection? ty) (ty/data? (:tenv ctx) ty) (= 'String ty)))

(defn- readable?
  "Is argument 0 readable?"
  [{:keys [ctx tys]}]
  (readable-type? ctx (first tys)))

(defn- readable-arg
  "A test that argument i is readable."
  [i]
  (fn [{:keys [ctx tys]}] (readable-type? ctx (nth tys i 'Any))))

(defn- bounded-int?
  "Is integer term x of type ty guaranteed to lie in [lo, hi]?"
  [ctx {:keys [x ty lo hi]}]
  (and (ty/integer-type? ty)
       (or (= 'None ty)
           (and (t/int-lit? x) (<= lo (second x) hi))
           (and (or (and (= 'Nat ty) (<= lo 0)) (true-at? ctx [:call '<= [:lit lo] x]))
                (true-at? ctx [:call '<= x [:lit hi]])))))

(defn- long-int?
  "Is integer term x of type ty guaranteed to fit in a 64-bit signed Long,
  as bit-shift-left, bit-shift-right, and repeat require?"
  [ctx x ty]
  (and (ty/integer-type? ty)
       (or (and (= :call (head x)) (contains? '#{bit-shift-left bit-shift-right} (second x)))
           (bounded-int? ctx {:x x :ty ty :lo Long/MIN_VALUE :hi Long/MAX_VALUE}))))

(defn- int32-int?
  "Is integer term x of type ty guaranteed to fit in a 32-bit signed Int,
  as nth requires?"
  [ctx x ty]
  (bounded-int? ctx {:x x :ty ty :lo Integer/MIN_VALUE :hi Integer/MAX_VALUE}))

(defn- drop-count?
  "Is integer term x of type ty guaranteed to be at most Integer/MAX_VALUE,
  as 2-arg drop requires on IDrop collections?"
  [ctx x ty]
  (and (ty/integer-type? ty)
       (or (= 'None ty)
           (and (t/int-lit? x) (<= (second x) Integer/MAX_VALUE))
           (true-at? ctx [:call '<= x [:lit Integer/MAX_VALUE]]))))

(defn- long-ints? [{:keys [ctx args tys]}]
  (every? true? (map #(long-int? ctx %1 %2) args tys)))

(defn- part?
  "Has x, a tuple or a value of a data type, an element i?"
  [ctx x i ty]
  (let [literal (when (t/int-lit? i) (second i))]
    (cond (and literal (ty/tuple-type? ty)) (< -1 literal (dec (count ty)))
          (not (ty/data? (:tenv ctx) ty)) false
          (= 0 literal) true
          :else (or (some? (k/term-type ctx [:call 'nth x i]))
                    (and literal (pos? literal) (some? (infer/field-type ctx x literal)))))))

(defn- vector-valued?
  "Is term v guaranteed to evaluate to a Clojure vector (not a list or nil)?"
  [ctx v]
  (or (ty/vec-type? (type-of ctx v))
      (= :vector (t/sq-kind v))
      (and (= :call (head v)) (contains? '#{vector vec mapv filterv subvec} (second v)))
      (and (= :call (head v)) (contains? '#{conj assoc update} (second v))
           (<= 3 (count v)) (vector-valued? ctx (nth v 2)))
      (and (= :call (head v)) (= 'into (second v))
           (or (= 2 (count v)) (and (<= 3 (count v)) (vector-valued? ctx (nth v 2)))))
      (true-at? ctx [:call 'vector? v])))

(defn- nth-returns? [{:keys [ctx args tys]}]
  (let [[x i] args, [ty i-ty] tys]
    (case (count args)
      2 (cond (not (ty/integer-type? i-ty)) false
              (= 'Nil ty) (int32-int? ctx i i-ty)
              (ty/sequence? ty) (and (true-at? ctx [:call '<= [:lit 0] i])
                                     (true-at? ctx [:call '< i [:call 'count x]])
                                     (or (vector-valued? ctx x)
                                         (int32-int? ctx i i-ty)
                                         (some-> (infer/seq-items x) count (<= Integer/MAX_VALUE))))
              :else (part? ctx x i ty))
      3 (and (int32-int? ctx i i-ty) (or (ty/sequence? ty) (ty/data? (:tenv ctx) ty)))
      false)))

(defn- subvec-returns? [{:keys [ctx args tys]}]
  (let [[v start end] args, [_ s-ty e-ty] tys]
    (and (vector-valued? ctx v)
         (case (count args)
           2 (and (ty/integer-type? s-ty)
                  (true-at? ctx [:call '<= [:lit 0] start])
                  (true-at? ctx [:call '<= start [:call 'count v]]))
           3 (and (ty/integer-type? s-ty) (ty/integer-type? e-ty)
                  (true-at? ctx [:call '<= [:lit 0] start])
                  (true-at? ctx [:call '<= start end])
                  (true-at? ctx [:call '<= end [:call 'count v]]))
           false))))

(defn- over-elements
  "Does the fn a call maps over a collection return at each element?"
  [{:keys [args tys fn-returns?]}]
  (fn-returns? (first args) [(ty/elem (second tys))] (second args)))

(defn- mapcat-returns? [{:keys [ctx args tys] :as call}]
  (and (over-elements call)
       (ty/collection? (infer/fn-type ctx (first args) [(ty/elem (second tys))]))))

(defn- map-indexed-returns? [{:keys [ctx args tys fn-returns?]}]
  (case (count args)
    1 true
    2 (and (readable-type? ctx (second tys))
           (fn-returns? (first args) ['Nat (ty/elem (second tys))] (second args)))
    false))

(defn- reduce-returns? [{:keys [ctx args tys fn-returns?]}]
  (let [[f _ coll] args]
    (fn-returns? f [(infer/call-type ctx 'reduce args) (ty/elem (nth tys 2))] coll)))

(defn- apply-returns? [{:keys [ctx args tys]}]
  (let [[f coll] args, ty (second tys)]
    (and (= :cfn (head f)) (ty/sequence? ty) (ty/integer-type? (ty/elem ty))
         (or (contains? '#{+ *} (second f))
             (and (contains? '#{< <= > >= max min} (second f)) (true-at? ctx [:call 'seq coll]))))))

(defn- comparable-type? [ty]
  (contains? '#{Int Nat String Keyword Symbol Bool Nil None} (ty/bare ty)))

(defn- comparator-fn?
  "Is cmp guaranteed to evaluate to a Clojure fn usable as a Comparator,
  independently of whether the input collection has any elements?"
  [cmp]
  (case (head cmp)
    (:cfn :dfn :fn) true
    :call (case (second cmp)
            complement (= 3 (count cmp))
            comp (case (count (subvec cmp 2))
                   0 true
                   1 (comparator-fn? (nth cmp 2))
                   true)
            false)
    false))

(defn- sort-by-returns? [{:keys [ctx args tys fn-returns?]}]
  (case (count args)
    2 (let [[kf coll] args, [_ c-ty] tys, e (ty/elem c-ty)]
        (and (readable-type? ctx c-ty)
             (fn-returns? kf [e] coll)
             (comparable-type? (infer/fn-type ctx kf [e]))))
    3 (let [[kf cmp coll] args, [_ _ c-ty] tys, e (ty/elem c-ty)]
        (and (readable-type? ctx c-ty)
             (comparator-fn? cmp)
             (fn-returns? kf [e] coll)
             (let [k-ty (infer/fn-type ctx kf [e])]
               (and (fn-returns? cmp [k-ty k-ty] nil)
                    (contains? '#{Int Nat Bool None} (infer/fn-type ctx cmp [k-ty k-ty]))))))
    false))

(defn comparator-free?
  "Is a single lookup (get cur k) on a value of ty guaranteed never to
  invoke a sorted-collection comparator?"
  [ctx ty]
  (let [b (ty/bare ty)]
    (or (ty/unsorted-mapping? b)
        (ty/unsorted-set? b)
        (ty/sequence? b)
        (ty/scalar? b)
        (ty/data? (:tenv ctx) b))))

(defn- all-levels-comparator-free?
  "Is every value reachable by repeated get from ty guaranteed never to
  be a sorted collection?"
  [ty]
  (let [b (ty/bare ty)]
    (cond (or (contains? '#{Nil None} b) (ty/scalar? b)) true
          (ty/hash-map-of? b) (all-levels-comparator-free? (nth b 2))
          (or (ty/hash-set-of? b) (ty/seq-type? b)) (all-levels-comparator-free? (second b))
          (ty/tuple-type? b) (every? all-levels-comparator-free? (rest b))
          :else false)))

(defn- get-in-next-type
  "Upper bound on (get cur k) for comparator-safety walking of get-in."
  [ty k]
  (let [b (ty/bare ty)]
    (cond (or (contains? '#{Nil None} b) (ty/scalar? b)) 'Nil
          (ty/hash-map-of? b) (ty/join 'Nil (nth b 2))
          (or (ty/hash-set-of? b) (ty/seq-type? b)) (ty/join 'Nil (second b))
          (ty/tuple-type? b) (if (and (t/int-lit? k) (< -1 (second k) (dec (count b))))
                               (ty/join 'Nil (nth b (inc (second k))))
                               (ty/join 'Nil (ty/join-all (rest b))))
          :else 'Any)))

(defn- get-in-path-safe?
  "Is walking literal path ks with get-in from m-ty guaranteed never to
  invoke a sorted-collection comparator?"
  [ctx m-ty ks]
  (loop [ty m-ty, [k & more] ks]
    (cond (nil? k) true
          (not (comparator-free? ctx ty)) false
          (empty? more) true
          :else (recur (get-in-next-type ty k) more))))

(defn- get-in-returns? [{:keys [ctx args tys]}]
  (let [[_ ks] args, [m-ty ks-ty] tys]
    (and (<= 2 (count args) 3)
         (readable-type? ctx ks-ty)
         (if-let [path (infer/seq-items ks)]
           (get-in-path-safe? ctx m-ty path)
           (or (true-at? ctx [:call 'zero? [:call 'count ks]])
               (true-at? ctx [:call '= [:call 'count ks] [:lit 0]])
               (true-at? ctx [:call 'empty? ks])
               (all-levels-comparator-free? m-ty)
               (and (comparator-free? ctx m-ty)
                    (true-at? ctx [:call '<= [:call 'count ks] [:lit 1]])))))))

(defn- empty-unsorted-mapping? [ty]
  (let [b (ty/bare ty)]
    (or (contains? '#{Nil None} b)
        (and (ty/hash-map-of? b) (= 'None (nth b 2))))))

(defn- nested-lookup-type [ty k]
  (let [b (ty/bare ty)]
    (cond (contains? '#{Nil None} b) 'Nil
          (and (map? b) (= :lit (head k)) (contains? b (second k)))
          (if (ty/maybe-type? ty) (ty/join 'Nil (get b (second k))) (get b (second k)))
          (ty/map-of? b) (ty/join 'Nil (nth b 2))
          :else 'Any)))

(defn- path-target
  "Walk literal path ks through unsorted mapping m of type m-ty.  Returns
  [leaf-term leaf-key] when every container along the path is an unsorted
  mapping, else nil."
  [m m-ty ks]
  (if (empty? ks)
    (when (ty/unsorted-mapping? m-ty) [m t/tnil])
    (loop [term m, ty m-ty, [k & more] ks]
      (when (ty/unsorted-mapping? ty)
        (if (empty? more)
          [term k]
          (recur [:call 'get term k] (nested-lookup-type ty k) more))))))

(defn- assoc-in-returns? [{:keys [ctx args tys]}]
  (let [[m ks] args, [m-ty ks-ty] tys]
    (and (= 3 (count args))
         (readable-type? ctx ks-ty)
         (if-let [path (infer/seq-items ks)]
           (some? (path-target m m-ty path))
           (or (empty-unsorted-mapping? m-ty)
               (and (ty/unsorted-mapping? m-ty) (true-at? ctx [:call '<= [:call 'count ks] [:lit 1]])))))))

(defn- update-returns? [{:keys [ctx args tys fn-returns?]}]
  (let [[m k f] args, [m-ty] tys]
    (and (<= 3 (count args))
         (ty/unsorted-mapping? m-ty)
         (fn-returns? f (into [(infer/call-type ctx 'get [m k])] (subvec tys 3)) nil))))

(defn- update-in-returns? [{:keys [ctx args tys fn-returns?]}]
  (let [[m ks f] args, [m-ty ks-ty] tys]
    (and (<= 3 (count args))
         (readable-type? ctx ks-ty)
         (let [leaf-ty (if-let [path (infer/seq-items ks)]
                         (when-let [[leaf-m leaf-k] (path-target m m-ty path)]
                           (infer/call-type ctx 'get [leaf-m leaf-k]))
                         (cond (empty-unsorted-mapping? m-ty) 'Nil
                               (and (ty/unsorted-mapping? m-ty) (true-at? ctx [:call '<= [:call 'count ks] [:lit 1]]))
                               (if (ty/map-of? (ty/bare m-ty)) (ty/join 'Nil (nth (ty/bare m-ty) 2)) 'Any)))]
           (and (some? leaf-ty)
                (fn-returns? f (into [leaf-ty] (subvec tys 3)) nil))))))

(defn- merge-with-returns? [{:keys [ctx args tys fn-returns?]}]
  (let [[f] args, m-tys (rest tys)]
    (cond (zero? (count args)) false
          (<= (count args) 2) true
          (not (every? ty/unsorted-mapping? m-tys)) false
          :else (some? (infer/merge-with-val-type ctx f m-tys #(fn-returns? f [%1 %2] nil))))))

(defn- pair-vectors? [x]
  (when-let [items (infer/seq-items x)]
    (every? #(and (= :vector (t/sq-kind %)) (= 2 (count (t/elems-list (second %))))) items)))

(declare xform-returns)

(defn- xform-comp [{:keys [args e coll] :as req}]
  (loop [cur e, c coll, [x & more] args]
    (if-not x
      [true cur]
      (let [[ok? nxt] (xform-returns (assoc req :xf x :e cur :coll c))]
        (if ok? (recur nxt nil more) [false 'Any])))))

(defn- xform-keep [{:keys [ctx fn-returns? args e coll]}]
  (let [[f] args, r (infer/fn-type ctx f [e])]
    [(fn-returns? f [e] coll) (if (= 'Nil r) 'None (ty/bare r))]))

(defn- xform-mapcat [{:keys [ctx fn-returns? args e coll]}]
  (let [[f] args, r (infer/fn-type ctx f [e])]
    [(and (fn-returns? f [e] coll) (ty/collection? r)) (ty/elem r)]))

(def ^:private xform-handlers
  {'map (fn [{:keys [ctx fn-returns? args e coll]}]
          (let [[f] args] [(fn-returns? f [e] coll) (infer/fn-type ctx f [e])]))
   'filter (fn [{:keys [fn-returns? args e coll]}] [(fn-returns? (first args) [e] coll) e])
   'remove (fn [{:keys [fn-returns? args e coll]}] [(fn-returns? (first args) [e] coll) e])
   'keep xform-keep
   'map-indexed (fn [{:keys [ctx fn-returns? args e coll]}]
                  (let [[f] args] [(fn-returns? f ['Nat e] coll) (infer/fn-type ctx f ['Nat e])]))
   'mapcat xform-mapcat
   'take (fn [{:keys [ctx args e]}] [(ty/integer-type? (type-of ctx (first args))) e])
   'drop (fn [{:keys [ctx args e]}] [(ty/integer-type? (type-of ctx (first args))) e])})

(defn- xform-returns
  "[ok? out-elem-ty] for transducer xf applied to elements of type e from coll."
  [{:keys [xf e] :as req}]
  (if-not (= :call (head xf))
    [false 'Any]
    (let [[_ f & args] xf]
      (cond (= 'comp f) (xform-comp (assoc req :args args))
            (and (= 'distinct f) (empty? args)) [true e]
            (= 1 (count args)) (if-let [h (get xform-handlers f)]
                                 (h (assoc req :args args))
                                 [false 'Any])
            :else [false 'Any]))))

(defn- into-returns? [{:keys [ctx args tys fn-returns?]}]
  (case (count args)
    (0 1) true
    2 (let [[_ from] args, [to-ty from-ty] tys]
        (and (readable-type? ctx from-ty)
             (or (ty/sequence? to-ty) (ty/unsorted-set? to-ty)
                 (and (ty/unsorted-mapping? to-ty)
                      (let [e (ty/elem from-ty)]
                        (or (ty/entry-type? (ty/bare e)) (ty/mapping? e) (pair-vectors? from)))))))
    3 (let [[_ xf from] args, [to-ty _ from-ty] tys]
        (and (readable-type? ctx from-ty)
             (let [[ok? out-e] (xform-returns {:ctx ctx :fn-returns? fn-returns? :xf xf
                                               :e (ty/elem from-ty) :coll from})]
               (and ok?
                    (or (ty/sequence? to-ty) (ty/unsorted-set? to-ty)
                        (and (ty/unsorted-mapping? to-ty)
                             (or (ty/entry-type? (ty/bare out-e)) (ty/mapping? out-e))))))))
    false))

(defn- dissoc-returns? [{:keys [args tys]}]
  (or (= 1 (count args))
      (and (< 1 (count args)) (ty/unsorted-mapping? (first tys)))))

(defn- disj-returns? [{:keys [args tys]}]
  (or (= 1 (count args))
      (and (< 1 (count args)) (ty/unsorted-set? (first tys)))))

(defn- merge-returns? [{:keys [args tys]}]
  (or (<= (count args) 1)
      (every? ty/unsorted-mapping? tys)))

(defn- keyword-returns? [{:keys [args tys]}]
  (case (count args)
    1 true
    2 (and (contains? '#{String Nil None} (ty/bare (first tys)))
           (contains? '#{String None} (second tys)))
    false))

(defn- entries
  "A table giving each of fs the entry."
  [fs entry]
  (zipmap fs (repeat entry)))

(def returning
  "clojure.core fn -> whether a call of it returns, given {:ctx :args :tys
  :fn-returns?}."
  (merge
    (entries '[str list vector hash-set comp writ.prove.term/strict] any-arguments)
    (entries '[not nil? some? true? false? boolean boolean? keyword? symbol? string? char? number?
               integer? map? vector? sequential? set? fn? identity complement]
             (arity 1))
    (entries '[= not= writ.prove.term/same] (arity 2))
    (entries '[pos? neg? zero? even? odd? abs inc dec] (both (arity 1) integers?))
    (entries '[+ *] integers?)
    (entries '[- < <= > >= min max] (both some-argument? integers?))
    (entries '[quot rem mod] (both (arity 2) integers? nonzero-divisor?))
    (entries '[bit-shift-left bit-shift-right] (both (arity 2) long-ints?))
    (entries '[seq first second rest next empty? count last butlast reverse vec] (both (arity 1) readable?))
    (entries '[keys vals] (both (arity 1) (argument 0 ty/mapping?)))
    (entries '[key val] (both (arity 1) (argument 0 ty/entry-type?)))
    (entries '[hash-map array-map] #(even? (count (:args %))))
    (entries '[map filter remove keep]
             (fn [{:keys [args tys] :as call}]
               (or (= 1 (count args))
                   (and (= 2 (count args)) (ty/collection? (second tys)) (over-elements call)))))
    (entries '[mapv filterv every? some not-any?]
             (both (arity 2) (argument 1 ty/collection?) over-elements))
    {'distinct (fn [{:keys [args] :as call}] (or (= 0 (count args)) (and (= 1 (count args)) (readable? call))))
     'take (fn [{:keys [args tys]}]
             (or (= 1 (count args))
                 (and (= 2 (count args)) (ty/integer-type? (first tys)) (ty/collection? (second tys)))))
     'drop (fn [{:keys [ctx args tys]}]
             (or (= 1 (count args))
                 (and (= 2 (count args))
                      (drop-count? ctx (first args) (first tys))
                      (ty/collection? (second tys)))))
     'nth nth-returns?
     'subvec subvec-returns?
     'get (fn [{:keys [ctx args tys]}] (and (<= 2 (count args) 3) (comparator-free? ctx (first tys))))
     'get-in get-in-returns?
     'contains? (both (arity 2) (argument 0 #(or (ty/unsorted-mapping? %) (ty/unsorted-set? %))))
     'assoc (both #(odd? (count (:args %))) #(< 1 (count (:args %))) (argument 0 ty/unsorted-mapping?))
     'assoc-in assoc-in-returns?
     'update update-returns?
     'update-in update-in-returns?
     'dissoc dissoc-returns?
     'disj disj-returns?
     'merge merge-returns?
     'merge-with merge-with-returns?
     'zipmap (both (arity 2) (readable-arg 0) (readable-arg 1))
     'set (both (arity 1) (argument 0 ty/collection?))
     'cons (both (arity 2) (argument 1 ty/collection?))
     'concat (fn [{:keys [tys]}] (every? ty/collection? tys))
     'conj (both some-argument? (argument 0 #(or (ty/sequence? %) (ty/unsorted-set? %))))
     'into into-returns?
     'keyword keyword-returns?
     'name (both (arity 1) (argument 0 #(contains? '#{String Keyword Symbol None} %)))
     'range (both (arity 1 2) integers?)
     'repeat (fn [{:keys [ctx args tys]}]
               (and (= 2 (count args)) (long-int? ctx (first args) (first tys))))
     'sort (both (arity 1) (argument 0 ty/sequence?)
                 (argument 0 #(contains? '#{Int Nat String Keyword None} (ty/elem %))))
     'sort-by sort-by-returns?
     'map-indexed map-indexed-returns?
     'mapcat (fn [{:keys [args tys] :as call}]
               (or (= 1 (count args))
                   (and (= 2 (count args)) (ty/collection? (second tys)) (mapcat-returns? call))))
     'reduce (both (arity 3) (argument 2 ty/collection?) reduce-returns?)
     'apply (both (arity 2) apply-returns?)}))

(defn returns?
  "Does a call of clojure.core's f return under ctx?  fn-returns? is asked,
  of a fn as a term, the types of its arguments and the collection the last
  comes from, whether that returns."
  [ctx f args fn-returns?]
  (if-let [entry (get returning f)]
    (boolean (entry {:ctx ctx :args (vec args) :fn-returns? fn-returns?
                     :tys (mapv #(if (contains? #{:fn :cfn :dfn} (head %)) 'Any (type-of ctx %)) args)}))
    false))
