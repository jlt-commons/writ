(ns writ.prove.symbolic.fns
  "The clojure.core fns symbolic evaluation runs on values: a handler each,
  by name, in handlers.  Those here run no term of their own; the ones
  that call back into evaluation are in writ.prove.symbolic.evaluate."
  (:require [writ.prove.symbolic.state :refer [give-up! fresh! define! interval conj-f throws! record-throw!
                                               path-mark path-used! facts! on-path with-pol flip-pol
                                               unreachable? pruned lazily path-atoms path-contradicts? fold]]
            [writ.prove.symbolic.value :refer [alts *same* own-entry? self-equal? elem-tmpls tmpls-of union-of
                                               merge-values lift lift2 truth int-of guarded-elems one-if forced?
                                               named! open! obj set-elems walk! as-map amap-store seq-of opaque?
                                               opaque-seq? num-test compare-int literal-ite? through-defs
                                               scale-ite unknown! kind-is? sequential-value? map-value?
                                               opaque-count opaque-rest opaque-seq]]
            [writ.prove.symbolic.unbounded :refer [loose-type of-shape? seq-elem seq-count within! seq-nth seq-first
                                                   seq-rest seq-last seq-append view-of as-view range-view
                                                   note-compare! plus?]]
            [writ.prove.symbolic.vars :refer [each-alt opaque-first]]
            [writ.prove.symbolic.coll :refer [with-same as-= member-of finite-set clj-set ordered equal same-key
                                              map-without map-assoc amap-lookup mlookup run-steps core-get
                                              apply-fn once-each image]]
            [writ.prove.symbolic.views :refer [step-view for-all! exists! some-in! view-agg view-count
                                               sorted-view]]))

(defn- nil-formula
  "The formula for 'v is nil'."
  [v]
  (cond (= :bottom v) false
        (:union v) (into [:or false] (for [[g x] (:union v)] (conj-f g (boolean (:nil x)))))
        :else (boolean (:nil v))))

(defn path-of
  "The keys of a path given as a vector of known length."
  [v]
  (cond (:vec v) (:vec v)
        :else (give-up! "a path that is not a vector of known length")))

;; --- clojure.core fns, one handler each -------------------------------------------
;;
;; A handler takes [st f args]: the state, the fn's name (one handler serves
;; several names, quot and mod alike) and the values it is applied to.
;; core-fns maps each name core* knows to its handler.

(defn- num1
  "Integer value a with g applied to its term."
  [st a g]
  (lift st (fn [x] {:int (g (int-of x))}) a))

(defn- core-plus [st _ args]
  (if (= 1 (count args))
    ;; (+ nil) is nil on Jolt, where the JVM throws
    (lift st (fn [x] (if (:nil x) x {:int (int-of x)})) (first args))
  (reduce (fn [acc x] (lift2 st (fn [p q] {:int [:+ (int-of p) (int-of q)]}) acc x)) {:int 0} args)))

(defn- core-minus [st _ [a :as args]]
  (if (= 1 (count args))
    (num1 st a (fn [x] [:neg x]))
    (reduce (fn [acc x] (lift2 st (fn [p q] {:int [:- (int-of p) (int-of q)]}) acc x)) a (rest args))))

(defn- product
  "The product of integer values p and q."
  [st p q]
  (let [s (fold (int-of p)) u (fold (int-of q))]
    (cond (integer? s) {:int [:* s u]}
          (integer? u) {:int [:* u s]}
          ;; one factor is one of a few literals, as a
          ;; lookup in a table of rates gives: a
          ;; product per literal, each linear
          (literal-ite? (through-defs st u)) {:int (scale-ite (through-defs st u) s)}
          (literal-ite? (through-defs st s)) {:int (scale-ite (through-defs st s) u)}
          ;; two unknowns: some integer, the same for the same
          ;; factors -- what follows from the product being
          ;; one value, and nothing of multiplication
          :else {:int (unknown! st '* (sort-by pr-str [s u]) :int)})))

(defn- core-times [st _ args]
  (reduce (fn [acc x] (lift2 st (fn [p q] (product st p q)) acc x)) {:int 1} args))

(defn- core-inc [st _ [a]] (num1 st a (fn [x] [:+ x 1])))

(defn- core-dec [st _ [a]] (num1 st a (fn [x] [:- x 1])))

(defn- core-abs [st _ [a]] (num1 st a (fn [x] [:abs x])))

(defn- core-division
  "quot, mod and rem, by a literal."
  [st f [a b]]
  (lift2 st (fn [x y]
              (let [k (int-of y)]
                (when-not (and (integer? k) (not (zero? k)))
                  (give-up! (str f " by a value that is not a literal")))
                {:int (case f
                        quot [:quot (int-of x) k]
                        mod [:mod (int-of x) k]
                        rem [:- (int-of x) [:* k [:quot (int-of x) k]]])}))
         a b))

(defn- shifted
  "Integer value x shifted left by integer value k."
  [st x k]
  (let [xv (fold (int-of x)) kv (fold (int-of k))]
    (cond
      (and (integer? xv) (integer? kv) (<= 0 kv 62)) {:int (bit-shift-left xv kv)}
      :else
      ;; x times 2^k for each k a shift can be; anything else
      ;; is a value the solver may choose, which proves less
      (let [other (fresh! st :int)
            [lo hi] (interval st kv)
            js (range (max 0 (or lo 0)) (inc (min 62 (or hi 62))))]
        {:int (reduce (fn [acc j] [:ite (define! st :bool [:= kv j]) [:* (bit-shift-left 1 j) xv] acc])
                      other (reverse js))}))))

(defn- core-shift [st _ [a b]]
  (lift2 st (fn [x k] (shifted st x k)) a b))

(defn- core-max [st _ [a :as args]]
  (reduce (fn [acc x] (lift2 st (fn [p q] {:int [:max (int-of p) (int-of q)]}) acc x)) a (rest args)))

(defn- core-min [st _ [a :as args]]
  (reduce (fn [acc x] (lift2 st (fn [p q] {:int [:min (int-of p) (int-of q)]}) acc x)) a (rest args)))

(defn- core-compare
  "<, <=, > and >=."
  [st f args]
  (if (= 1 (count args))
    {:bool true}
    {:bool (reduce conj-f true
                   (map (fn [x y] (truth (lift2 st (fn [p q]
                                                     (when (and (contains? p :int) (contains? q :int))
                                                       (note-compare! st (int-of p) (int-of q)))
                                                     {:bool (num-test st f [p q] #(compare-int (keyword (name f)) p q))}) x y)))
                        args (rest args)))}))

(defn- core-equals [st _ args]
  (if (= 1 (count args))
    {:bool true}
    {:bool (reduce conj-f true
                   ;; the same symbolic value is equal to itself, when
                   ;; it is = to itself: no need to split it into its
                   ;; alternatives
                   (map (fn [x y] (if (and (= x y) (self-equal? x)) true (truth (lift2 st (fn [p q]
                                                                       (when (and (contains? p :int) (contains? q :int))
                                                                         (note-compare! st (int-of p) (int-of q)))
                                                                       {:bool (equal st p q)}) x y))))
                        args (rest args)))}))

(defn- core-same
  "writ.spec/same: = with a NaN the same as itself.  The values here hold
  no NaN of their own (a ! type gives up), so it is = but that a record's
  other entries, copied into a new map, are the same as themselves."
  [st f args]
  (if (= 2 (count args))
    (binding [*same* true] (core-equals st f args))
    (give-up! "same of other than two values")))

(defn- core-not [_ _ [a]] {:bool [:not (truth a)]})

(defn- core-boolean [_ _ [a]] {:bool (truth a)})

(defn- core-zero? [st _ [a]]
  (lift st (fn [x] {:bool (num-test st 'zero? [x] #(vector := (int-of x) 0))}) a))

(defn- core-pos? [st _ [a]]
  (lift st (fn [x] {:bool (num-test st 'pos? [x] #(vector :> (int-of x) 0))}) a))

(defn- core-neg? [st _ [a]]
  (lift st (fn [x] {:bool (num-test st 'neg? [x] #(vector :< (int-of x) 0))}) a))

;; a remainder by 2, as integer arithmetic has it
(defn- core-even? [st _ [a]] (lift st (fn [x] {:bool [:= [:mod (int-of x) 2] 0]}) a))

(defn- core-odd? [st _ [a]] (lift st (fn [x] {:bool [:= [:mod (int-of x) 2] 1]}) a))

(defn- core-true?
  "true? and false?: the one boolean, whatever the value's shape: a boolean
  is it or not, nil and any other known shape is neither, and an opaque
  value answers as some boolean, the same each time it is asked."
  [st f [a]]
  (lift st (fn [x]
             (cond
               (contains? x :bool) {:bool (if (= 'true? f) (:bool x) [:not (:bool x)])}
               (or (:nil x) (contains? x :int) (contains? x :const) (:map x) (:vec x) (:set x)
                   (:seqv x) (:amap x))
               {:bool false}
               :else {:bool (unknown! st f x :bool)}))
        a))

(defn- core-identity [_ _ [a]] a)

(defn- core-hash-set [st _ args] (clj-set (finite-set st (map (fn [x] [true x]) args) true)))

(defn- core-set [st _ [a]]
  (lift st (fn [x] (clj-set
                     (cond (:set x) {:set (-> (:set x) (assoc :distinct true) (dissoc :obj :ordered :kind))}
                           (as-view x)
                           (let [v (as-view x)]
                             {:set {:mem (fn [y] (as-= #(exists! st v {:fn (fn [[e]] {:bool (equal st e y)})})))
                                    :distinct true}})
                           :else (finite-set st (map (fn [e] [true e]) (seq-of x)) true))))
        a))

(defn- core-set?
  "set?: true of a Clojure set, false of a seq drawn from one and of any
  other shape; of a value of type Any, a boolean the solver may choose."
  [st _ [a]]
  (lift st (fn [x] {:bool (cond (:set x) (boolean (:clj-set (:set x)))
                                (opaque? x) (unknown! st 'set? x :bool)
                                :else false)})
        a))

(defn- set-conj
  "Set s with x in it."
  [st s x]
  {:set (cond-> {:mem (fn [e] [:or ((:mem s) e) (as-= #(truth (lift2 st (fn [p q] {:bool (equal st p q)}) e x)))])
                 :distinct (:distinct s)
                 :clj-set (:clj-set s)
                 :tmpls (tmpls-of (elem-tmpls s) [x])
                 :elem (or (:elem s) x)}
          (:elems s) (assoc :elems (conj (:elems s) [true x])))})

(defn- set-disj
  "Set s without x."
  [st s x]
  (let [differs (fn [e] [:not (as-= #(truth (lift2 st (fn [p q] {:bool (equal st p q)}) e x)))])]
    {:set (cond-> {:mem (fn [e] [:and ((:mem s) e) (differs e)])
                   :distinct (:distinct s)
                   :clj-set (:clj-set s)
                   :tmpls (elem-tmpls s)
                   :elem (:elem s)}
            (:elems s) (assoc :elems (mapv (fn [[g e]] [(conj-f g (differs e)) e]) (:elems s))))}))

(defn- core-conj
  "conj onto a set, nil, a list or seq, a vector of known elements or of
  unknown length (after its last), or a map of known entries; translation
  already reads conj onto a value known to be a vector.  Other values are
  outside."
  [st _ [a & xs :as args]]
  (reduce
    (fn [acc x]
      (lift st (fn [c]
                 (cond (and (:set c) (:clj-set (:set c))) (set-conj st (:set c) x)
                       (:nil c) {:vec [x] :kind :seq}
                       (and (:vec c) (= :vector (:kind c))) (update c :vec conj x)
                       (and (:seqv c) (= :vector (:kind (:seqv c)))) (seq-append c [x])
                       (and (:vec c) (= :seq (:kind c))) {:vec (into [x] (:vec c)) :kind :seq}
                       :else (give-up! "conj onto a value not known to be a set, a seq or a vector")))
            acc))
    ;; (conj) is []
    (if (seq args) a {:vec [] :kind :vector}) xs))

(defn- core-disj
  "disj from a set, or from nil, which stays nil; Clojure throws on any
  other value, which is outside."
  [st _ [a & xs]]
  (reduce
    (fn [acc x]
      (lift st (fn [c]
                 (cond (and (:set c) (:clj-set (:set c))) (set-disj st (:set c) x)
                       (:nil c) c
                       :else (give-up! "disj from a value not known to be a set")))
            acc))
    a xs))

(defn- core-range
  "The integers from a up to b: a set by membership, its bounds kept, so
  whether it is empty, its count, and its meeting with another range are
  read off them."
  [st _ [a b :as args]]
  (if (<= 1 (count args) 2)
    (let [[lo hi] (if (= 1 (count args)) [{:int 0} a] [a b])]
      (lift2 st (fn [l h]
                  (let [l (int-of l) h (int-of h)]
                    {:set {:mem (each-alt (fn [x] (if (contains? x :int) [:and [:<= l (int-of x)] [:< (int-of x) h]] false)))
                           :interval [l h]
                           :distinct true}}))
             lo hi))
    (give-up! "range with a step")))

(defn- core-intersection [st _ [a b :as args]]
  (if (= 2 (count args))
    (lift2 st (fn [x y]
                (when-not (and (:set x) (:set y)) (give-up! "intersection of values that are not sets"))
                (let [sx (:set x) sy (:set y)]
                  {:set (cond-> {:mem (fn [e] [:and ((:mem sx) e) ((:mem sy) e)]) :distinct true :clj-set true
                                  :tmpls (or (elem-tmpls sx) (elem-tmpls sy))}
                          (and (:interval sx) (:interval sy))
                          (assoc :interval [[:max (first (:interval sx)) (first (:interval sy))]
                                            [:min (second (:interval sx)) (second (:interval sy))]]))}))
           a b)
    (give-up! "intersection of other than two sets")))

(defn- core-union
  "set-union and set-difference."
  [st f [a b :as args]]
  (if (= 2 (count args))
    (lift2 st (fn [x y]
                (when-not (and (:set x) (:set y)) (give-up! (str (name f) " of values that are not sets")))
                (let [sx (:set x) sy (:set y)]
                  {:set {:mem (if (= 'set-union f)
                                (fn [e] [:or ((:mem sx) e) ((:mem sy) e)])
                                (fn [e] [:and ((:mem sx) e) [:not ((:mem sy) e)]]))
                         :distinct true
                         :clj-set true
                         :tmpls (if (= 'set-union f)
                                  (tmpls-of (elem-tmpls sx) (elem-tmpls sy))
                                  (elem-tmpls sx))}}))
           a b)
    (give-up! (str (name f) " of other than two sets"))))

(defn- set-count
  "The count of a set value: of a range, from its bounds; else of its
  elements, each counted once when it is a set."
  [st x]
  (if-let [[lo hi] (:interval (:set x))]
    {:int [:max 0 [:- hi lo]]}
    (let [{:keys [distinct]} (:set x)
          elems (set-elems st (:set x))]
      (when-not elems (give-up! "the count of a set of unknown size"))
      {:int (into [:+ 0]
                  (map-indexed
                    (fn [i [g v]]
                      [:ite (if distinct
                              (conj-f g [:not (member-of st (take i elems) v)])
                              g)
                       1 0])
                    elems))})))

(defn- guarded-vec-contains?
  "contains? on a guarded vector (a :set with :kind :vector): integer index in bounds."
  [st sv x]
  (cond (contains? x :int) {:bool [:and [:<= 0 (:int x)] [:< (:int x) (:int (set-count st sv))]]}
        (opaque? x) (give-up! "contains? on a vector with a key of unknown type")
        :else {:bool false}))

(defn- core-contains? [st _ [a b]]
  (lift2 st (fn [sv x]
              (cond (and (:set sv) (:clj-set (:set sv))) {:bool ((:mem (:set sv)) x)}
                    (and (:set sv) (= :vector (:kind (:set sv)))) (guarded-vec-contains? st sv x)
                    (:amap sv) {:bool (first (amap-lookup st sv x))}
                    (:mmap sv) {:bool (first (mlookup st sv x))}
                    (:map sv) (do (named! st sv x same-key)
                                  {:bool (into [:or false] (for [[p k _] (:map sv)] (conj-f p (same-key st x k))))})
                    (:nil sv) {:bool false}
                    :else (give-up! "contains? on a value that is not a set or map")))
         a b))

(defn- filtered
  "xs, a collection, with only the elements fn value a holds of."
  [st a xs]
  (cond
    (:nil xs) {:vec [] :kind :seq}
    (as-view xs) (step-view st (as-view xs) [:filter a])
    :else
    (let [keep? (fn [e] (truth (apply-fn st a [e])))
          sx (cond (:set xs) (:set xs)
                   ;; a seq of known length, filtered: which
                   ;; elements stay depends on the tests,
                   ;; and they stay in order
                   (:vec xs) (:set (ordered st (map (fn [e] [true e]) (:vec xs))))
                   :else (seq-of xs))]
      {:set {:mem (fn [e] [:and ((:mem sx) e) (keep? e)])
             :elems (when (:elems sx) (vec (for [[g v] (:elems sx)] [(conj-f g (keep? v)) v])))
             :distinct (:distinct sx)
             :ordered (:ordered sx)
             :tmpls (elem-tmpls sx)
             :elem (:elem sx)}})))

(defn- core-filter [st _ [a b]]
  (lift st (fn [xs] (lazily #(filtered st a xs))) b))

(defn- core-complement [st _ [a]]
  {:fn (fn [vs] {:bool [:not (truth (apply-fn st a vs))]}) :derived [:not a]})

(defn- core-comp [st _ args]
  (if (empty? args)
    {:fn (fn [vs] (first vs))}
    {:fn (fn [vs] (reduce (fn [acc h] (apply-fn st h [acc]))
                          (apply-fn st (last args) vs)
                          (rest (reverse args))))
     :derived (into [:comp] args)}))

(defn- core-key [st _ [a]]
  (lift st (fn [e] (if (and (:vec e) (= 2 (count (:vec e)))) (first (:vec e)) (give-up! "key of a value that is not a map entry"))) a))

(defn- core-val [st _ [a]]
  (lift st (fn [e] (if (and (:vec e) (= 2 (count (:vec e)))) (second (:vec e)) (give-up! "val of a value that is not a map entry"))) a))

(defn- core-keep
  "keep over a seq of known length or a view: f's values, each there when it
  is not nil."
  [st _ [a b]]
  (lift st (fn [xs]
             (cond
               (:nil xs) {:vec [] :kind :seq}
               (as-view xs) (step-view st (as-view xs) [:keep a])
               (guarded-elems xs)
               (ordered st (for [[g e] (guarded-elems xs)
                                 :let [v (lazily #(apply-fn st a [e]))]]
                             [(conj-f g [:not (nil-formula v)]) v]))
               :else (give-up! "keep over a collection of unknown size or order")))
        b))

(defn- core-map
  "map and mapcat."
  [st f [a b]]
  (lift st (fn [xs]
             (lazily
               #(cond
                  (and (= 'map f) (as-view xs))
                  (step-view st (as-view xs) [:map a])
                  (:vec xs) {:vec (if (= 'map f)
                                    (mapv (fn [x] (apply-fn st a [x])) (:vec xs))
                                    (vec (mapcat (fn [x] (seq-of (apply-fn st a [x]))) (:vec xs))))
                             :kind :seq}
                  (:set xs) (image st f a (:set xs))
                  :else {:vec (seq-of xs) :kind :seq})))
        b))

(defn- core-map-indexed
  "A fn of each element's index and the element: the index is its place,
  from the slice's start, so only while no filter has renumbered the
  elements, and not over a map, whose order is unknown."
  [st _ [a b]]
  (lift st (fn [xs]
             (cond
               (:nil xs) {:vec [] :kind :seq}
               (:vec xs) {:vec (vec (map-indexed (fn [i e] (lazily #(apply-fn st a [{:int i} e]))) (:vec xs)))
                          :kind :seq}
               (and (:seqv xs) (as-view xs)) (step-view st (as-view xs) [:map-indexed a])
               (and (:view xs) (:seqv (:src (:view xs)))
                    (every? #(contains? #{:map :map-indexed} (first %)) (:steps (:view xs))))
               (step-view st xs [:map-indexed a])
               :else (give-up! "map-indexed over a collection of unknown order")))
        b))

(defn- core-list [_ _ args] {:vec (vec args) :kind :seq})

(defn- core-vector [_ _ args] {:vec (vec args) :kind :vector})

(defn- ordered-vec [x]
  (let [es (:elems (:set x))]
    (cond (every? (comp false? first) es) {:vec [] :kind :vector}
          (every? (comp true? first) es) {:vec (mapv second es) :kind :vector}
          :else (assoc-in x [:set :kind] :vector))))

(defn- core-vec [st _ [a]]
  (lift st (fn [x] (cond (:seqv x) (assoc-in x [:seqv :kind] :vector)
                         (:view x) (assoc-in x [:view :kind] :vector)
                         (and (:set x) (:ordered (:set x))) (ordered-vec x)
                         :else {:vec (seq-of x) :kind :vector})) a))

(defn- core-vector? [st _ [a]]
  (lift st (fn [x] {:bool (cond (:seqv x) (if-let [k (:kind (:seqv x))] (= :vector k) (unknown! st 'vector? x :bool))
                                (:view x) (if-let [k (:kind (:view x))] (= :vector k) false)
                                (and (:set x) (:ordered (:set x))) (= :vector (:kind (:set x)))
                                :else (kind-is? st x))}) a))

(defn- core-nil? [st _ [a]] (lift st (fn [x] {:bool (boolean (:nil x))}) a))

(defn- core-const?
  "keyword?, symbol?, string? and char?."
  [st f [a]]
  (let [want ({'keyword? :keyword 'symbol? :symbol 'string? :string 'char? :char} f)]
    (lift st (fn [x]
               {:bool (cond
                        (contains? x :const) (if-let [k (:ctype x)] (= want k) (unknown! st f x :bool))
                        ;; an opaque value is none of the constants
                        :else false)})
          a)))

(defn- core-boolean? [st _ [a]] (lift st (fn [x] {:bool (contains? x :bool)}) a))

(defn- core-some? [st _ [a]] (lift st (fn [x] {:bool (not (:nil x))}) a))

;; an opaque value is none of the integers, so it is not one
(defn- core-integer? [st _ [a]] (lift st (fn [x] {:bool (contains? x :int)}) a))

;; a fn value is one; a law's values are data, so no other is
(defn- core-fn? [st _ [a]] (lift st (fn [x] {:bool (contains? x :fn)}) a))

(defn- core-seq?
  "seq?: a sequential value not known to be a vector is one, as a list or
  a lazy seq is; one that may be either answers as vector? does, negated."
  [st _ [a]]
  (lift st (fn [x] {:bool (cond (:seqv x) (if-let [k (:kind (:seqv x))] (not= :vector k) [:not (unknown! st 'vector? x :bool)])
                                (:view x) (not= :vector (:kind (:view x)))
                                (:set x) (and (not (:clj-set (:set x))) (not= :vector (:kind (:set x))))
                                (:vec x) (if-let [k (:kind x)] (not= :vector k) [:not (unknown! st 'vector? x :bool)])
                                (opaque? x) (unknown! st 'seq? x :bool)
                                (contains? x :repeat) true
                                :else false)})
        a))

(defn- core-sequential? [st _ [a]]
  (lift st (fn [x] {:bool (if (or (:seqv x) (:view x) (contains? x :repeat)) true (sequential-value? st x))}) a))

(defn- core-map? [st _ [a]]
  (lift st (fn [x] {:bool (cond (or (:map x) (:amap x) (:mmap x)) true
                                (or (:seqv x) (:view x)) false
                                :else (map-value? st x))}) a))

(defn- closed-map
  "The formula for (closed? m ks), m a map of guarded entries, ks a set of
  known elements: each entry present is at a key of ks, and a record's
  value holds no key it does not name (:none).  Those keys are apart
  from its named ones, so where ks holds only named keys that is all it
  takes; where ks holds others, a record's other keys may be among them,
  and closed? is a boolean the solver may choose but only where each
  entry present is at a key of ks, and true where there are no others."
  [st m ks]
  (let [es (or (set-elems st (:set ks)) (give-up! "closed? over a set of unknown elements"))
        mem (:mem (:set ks))
        mark (path-mark st)
        named-ok (reduce conj-f true (for [[p k _] (:map m)] [:or [:not p] (mem k)]))
        n (:none m)]
    (cond
      (not (:rest m)) named-ok
      (and (some? n) (every? (fn [[g l]] (and (true? g) (some #(= l (second %)) (:map m)))) es))
      (conj-f named-ok n)
      :else (let [u (unknown! st 'closed? [(mapv (fn [[_ k _]] k) (:map m)) (:rest m) (mapv second es)] :bool)]
              (facts! st mark [[:=> u named-ok]])
              (when (some? n) (facts! st mark [[:=> (conj-f n named-ok) u]]))
              u))))

(defn- core-closed?
  "writ.spec/closed?: is the value a map with no keys but those of ks?
  Nothing but a map is: a vector, a seq, a set or nil is not."
  [st _ [a b]]
  (lift2 st (fn [x ks]
              (when-not (:set ks) (give-up! "closed? over keys that are not a set"))
              (cond (:map x) {:bool (closed-map st x ks)}
                    (or (:amap x) (:mmap x)) (give-up! "closed? of a map of unknown size")
                    (opaque? x) (give-up! "closed? of a value of type Any")
                    :else {:bool false}))
         a b))

(defn- core-hash-map [st _ args]
  (reduce (fn [m [k v]] (map-assoc st m k v true)) {:map []} (partition 2 args)))

(defn- vector-assoc
  "(assoc x i v) of a vector of known elements: v at i, or after the last
  when i is its count; at any other index Clojure throws."
  [st x i v]
  (let [k (int-of i)
        xs (:vec x)
        n (count xs)
        at (fn [j] (assoc x :vec (if (= j n) (conj xs v) (assoc xs j v))))]
    (if (integer? k)
      (if (<= 0 k n) (at k) (throws!))
      (do (record-throw! st [:not (into [:or false] (for [j (range (inc n))] [:= k j]))])
          (reduce (fn [acc j] (merge-values st (define! st :bool [:= k j]) (at j) acc))
                  :bottom (reverse (range (inc n))))))))

(defn- seqv-assoc
  "(assoc x i v) of a vector of unknown length: of an index below its count, a vector
  over a base of its own, of the same count, whose element at each index it is read at
  is v at i and x's element elsewhere (a frame fact, stated at each such index as a
  prefix step is); of its count, x with v after it; at any other index Clojure throws.
  What y's elements are said to be, by their type, v must be too: they are of x's type
  but for what it says of a value beyond its shape (a Nat is an Int), and a v of
  another shape is outside."
  [st x i v]
  (if-not (contains? i :int)
    (throws!)
    (let [k (int-of i)
          n (seq-count x)
          b {:id (symbol (str "%vec" (:n (swap! st update :n inc)))) :args []}
          et (loose-type (:et (:seqv x)))
          y {:seqv {:base b :off 0 :len n :sfx [] :kind :vector :et et}}
          in (within! st k n)
          mark (path-mark st)
          w (on-path st in
              (fn [] (pruned st
                       (fn [] (lift st (fn [z] (if (of-shape? st z et) z
                                                   (give-up! "a vector given an element of another type")))
                                    v)))))
          ;; w is v on this path only, when the path left some of v out
          at (if (= mark (path-mark st)) true (into [:and in] (:path @st)))]
      (swap! st update :prefixes (fnil conj [])
             {:base b
              :fact (with-same (fn [j] [:=> (conj-f at [:and [:<= 0 j] [:< j n]])
                             (truth (lift2 st (fn [p q] {:bool (equal st p q)})
                                           (seq-elem st y j)
                                           (merge-values st (define! st :bool [:= j k]) w (second (seq-nth st x j)))))]))})
      (record-throw! st [:not [:and [:<= 0 k] [:<= k n]]])
      (merge-values st in (if (= :bottom w) :bottom y)
                    (merge-values st (define! st :bool [:= k n]) (seq-append x [v]) :bottom)))))

(defn- core-assoc [st _ [a :as args]]
  ;; an assoc of the very object a map holds at k is the map itself, the
  ;; variable's own object still (writ-c7d.121)
  (reduce (fn [m [k v]] (lift st (fn [mm] (cond (own-entry? mm k v) mm
                                                (:amap mm) (amap-store mm k true v)
                                                (and (:vec mm) (= :vector (:kind mm)))
                                                (lift st (fn [kk] (vector-assoc st mm kk v)) k)
                                                (and (:seqv mm) (= :vector (:kind (:seqv mm))))
                                                (lift st (fn [kk] (seqv-assoc st mm kk v)) k)
                                                :else (map-assoc st (as-map mm) k v true)))
                              m))
          a (partition 2 (rest args))))

(defn- core-dissoc [st _ [a :as args]]
  (reduce (fn [m k] (lift st (fn [mm] (if (:amap mm) (amap-store mm k false {:nil true}) (map-without st (as-map mm) k true))) m))
          a (rest args)))

(defn- merged
  "Map mm with the entries of map nn over it."
  [st mm nn]
  (cond
    (:nil nn) mm
    (not (every? #(or (:amap %) (:mmap %) (:map %) (:nil %)) [mm nn])) (give-up! "a merge of a value that is not a map")
    ;; a map of unknown size in it: merged by lookup
    (some #(or (:amap %) (:mmap %)) [mm nn])
    {:mmap {:op :merge :a mm :b nn}}
    :else
    (do (walk! st nn "merging in the entries")
        (reduce (fn [acc [p k v]] (map-assoc st acc k v p))
                (as-map mm) (:map (as-map nn))))))

(defn- core-merge [st _ args]
  (if (empty? args)
    {:nil true}
    (reduce (fn [m n] (lift2 st (fn [mm nn] (merged st mm nn)) m n))
            ;; merge gives back a first argument that is no map as conj would
            ;; read it, and nil for false
            (map (fn [a] (lift st (fn [x] (if (or (:map x) (:amap x) (:mmap x) (:nil x)) x
                                              (give-up! "a merge of a value that is not a map")))
                               a))
                 args))))

(defn- non-seqable-value?
  "True when (seq v) always throws on Jolt: a non-seqable scalar or fn."
  [v]
  (boolean
    (or (contains? v :int)
        (contains? v :bool)
        (:fn v)
        (and (contains? v :const)
             (contains? #{:keyword :symbol :char} (:ctype v))))))

(defn- map-conj-throws?
  "True when (conj {} v) always throws on Jolt: a vector whose length is not 2,
  or a non-seqable scalar or fn."
  [v]
  (boolean
    (or (and (:vec v) (= :vector (:kind v)) (not= 2 (count (:vec v))))
        (non-seqable-value? v))))

(defn- live-entry-arms
  "Expand guarded entry [g e] into live [guard arm] pairs under st's path."
  [st g e]
  (let [atoms (path-atoms st (:path @st))]
    (reduce (fn [acc [h a]]
              (let [g* (conj-f g h)]
                (cond
                  (false? g*) acc
                  (path-contradicts? atoms g*) (do (path-used! st) acc)
                  :else (conj acc [g* a]))))
            [] (alts e))))

(defn- classify-entry-arm
  "Classify one live [g* a] arm of a map entry for into-map."
  [st acc [g* a]]
  (cond
    (:nil a) (assoc acc :kept? true)
    (and (:vec a) (= :vector (:kind a)) (= 2 (count (:vec a))))
    (-> acc
        (assoc :kept? true)
        (update :pairs conj [g* (first (:vec a)) (second (:vec a))]))
    (map-conj-throws? a) (do (record-throw! st g*) acc)
    :else
    (do (on-path st g* #(pruned st (fn [] (give-up! "into a map with an entry that is not a pair"))))
        acc)))

(defn- classify-map-entry
  "Expand guarded entry [g e] into {:pairs [[g* k v] ...] :always-throws? bool},
  recording throws on invalid arms and giving up on unmodelled entry shapes."
  [st g e]
  (let [atoms (path-atoms st (:path @st))]
    (cond
      (false? g) {:pairs [] :always-throws? false}
      (path-contradicts? atoms g) (do (path-used! st) {:pairs [] :always-throws? false})
      (= :bottom e) (do (record-throw! st g) {:pairs [] :always-throws? (true? g)})
      :else
      (let [arms (live-entry-arms st g e)
            res (reduce #(classify-entry-arm st %1 %2) {:pairs [] :kept? false} arms)]
        {:pairs (:pairs res)
         :always-throws? (and (true? g) (not (:kept? res)))}))))

(defn- pair-keys-distinct?
  "True when two guarded map entries cannot both be present with equal keys."
  [st [gi ki _] [gj kj _]]
  (let [both (conj-f gi gj)]
    (if (false? both)
      true
      (let [collide (conj-f both (same-key st ki kj))]
        (cond
          (false? collide) true
          (true? collide) false
          :else (and (= :unsat (on-path st collide #(unreachable? st)))
                     (do (path-used! st) true)))))))

(defn- distinct-entry-keys?
  "True when no two guarded entries in pairs can collide on a key."
  [st pairs]
  (let [n (count pairs)]
    (every? true?
            (for [i (range n)
                  j (range (inc i) n)]
              (pair-keys-distinct? st (nth pairs i) (nth pairs j))))))

(defn- into-map-elems
  "Fold guarded entry values es into map value x.  When ordered? is false,
  potentially live entry keys must be pairwise distinct."
  [st x es ordered?]
  (let [collected (reduce (fn [pairs [g e]]
                            (let [part (classify-map-entry st g e)]
                              (if (:always-throws? part)
                                (reduced :bottom)
                                (into pairs (:pairs part)))))
                          [] es)]
    (cond
      (= :bottom collected) :bottom
      (and (not ordered?) (not (distinct-entry-keys? st collected)))
      (give-up! "into a map from an unordered collection with duplicate keys")
      :else (reduce (fn [acc [g k v]] (map-assoc st acc k v g)) x collected))))

(defn- filtered-amap-entries?
  "True when x is an empty non-record map and y is a filtered view of an amap's entries."
  [x y]
  (boolean
    (and (= [] (:map x))
         (not (:rest x))
         (:view y)
         (= :entries (:proj (:view y)))
         (:amap (:src (:view y)))
         (every? #(= :filter (first %)) (:steps (:view y))))))

(defn- into-map-set
  "Fold finite set value y into map value x."
  [st x y]
  (let [s (:set y)
        es (set-elems st s)]
    (when-not es
      (give-up! "into a map from a set of unknown elements"))
    (let [walk (if (and (:distinct s) (not (:ordered s)))
                 (once-each st es)
                 es)]
      (into-map-elems st x walk (boolean (:ordered s))))))

(defn- into-map
  "(into x y) when x is a :map value."
  [st x y]
  (cond
    (filtered-amap-entries? x y)
    {:mmap {:op :entries :a (:src (:view y)) :steps (:steps (:view y))}}
    (:nil y) x
    (:vec y) (into-map-elems st x (mapv (fn [e] [true e]) (:vec y)) true)
    (:set y) (into-map-set st x y)
    (:map y) (merged st x y)
    (non-seqable-value? y) (throws!)
    :else (give-up! "into a map from a collection of unknown elements")))

(defn- into-value
  "(into x y): y's elements added to set x or map x."
  [st x y]
  (cond
    (:map x) (into-map st x y)
    (and (:set x) (:clj-set (:set x)))
    (let [sy (if (:set y) (:set y) (:set (finite-set st (map (fn [e] [true e]) (seq-of y)) false)))
          sx (:set x)]
      {:set {:mem (fn [e] [:or ((:mem sx) e) ((:mem sy) e)])
             :elems (when (and (:elems sx) (:elems sy)) (into (:elems sx) (:elems sy)))
             :distinct true
             :clj-set (:clj-set sx)
             :tmpls (tmpls-of (elem-tmpls sx) (elem-tmpls sy))
             :elem (or (:elem sx) (:elem sy))}})
    :else (give-up! "into a value that is not a set or map")))

(defn- core-into [st _ args]
  (when-not (= 2 (count args))
    (give-up! "into with other than two arguments"))
  (lift2 st (fn [x y] (into-value st x y)) (first args) (second args)))

;; one value over and over: only as zipmap's values
(defn- core-repeat [_ _ [a :as args]]
  (if (= 1 (count args)) {:repeat a} (give-up! "repeat of a count")))

(defn- zipped
  "(zipmap ks vs) of keys whose elements are known: each key holding x
  when vs repeats x, whatever their order; else the keys and values in
  order, as many as the shorter has, a later key's value winning."
  [st ks vs]
  (cond
    (contains? vs :repeat)
    (let [es (cond (:vec ks) (mapv (fn [k] [true k]) (:vec ks))
                   (:set ks) (set-elems st (:set ks))
                   (:nil ks) []
                   :else nil)]
      (when es
        (reduce (fn [m [g k]] (map-assoc st m k (:repeat vs) g)) {:map []} es)))
    (and (:vec ks) (or (:vec vs) (:nil vs)))
    (reduce (fn [m [k v]] (map-assoc st m k v true)) {:map []} (map vector (:vec ks) (:vec vs)))
    (:nil ks) {:map []}
    :else nil))

;; (zipmap (keys m) (repeat x)): m's keys, each holding x
(defn- core-zipmap [st _ [a b]]
  (lift2 st (fn [ks vs]
              (let [{:keys [src proj steps]} (:view ks)]
                (cond
                  (and (:view ks) (= :keys proj) (empty? steps) (:amap src) (contains? vs :repeat))
                  {:mmap {:op :keys-of :a src :x (:repeat vs)}}
                  :else (or (zipped st ks vs)
                            (give-up! "zipmap of keys whose elements are not known")))))
         a b))

;; two maps merged with f where both hold a key, read by lookup
(defn- core-merge-with [st _ [a b c :as args]]
  (if (= 3 (count args))
    (lift2 st (fn [mm nn]
                (cond (:nil nn) mm
                      (:nil mm) nn
                      :else {:mmap {:op :merge-with :f a :a mm :b nn}}))
           b c)
    (give-up! "merge-with of other than two maps")))

(defn- or-nil-when-empty
  "The keys or vals s of a map of guarded entries: nil where no entry is
  there, as (keys {}) is."
  [st s]
  (let [gs (map first (:elems (:set s)))]
    (cond (every? false? gs) {:nil true}
          (some true? gs) s
          :else (let [some-there (define! st :bool (into [:or false] gs))]
                  (union-of st [[some-there s] [[:not some-there] {:nil true}]])))))

(defn- record-keys
  "The keys of record value m, which may hold keys it does not name: its
  named keys where it holds no others (:none), else those and some more.
  Membership says so; its elements, :closed-elems, are read only under
  :none (set-elems); and nil when it holds none at all."
  [st m]
  (let [es (mapv (fn [[p k _]] [p k]) (:map m))
        n (:none m)
        named (:mem (:set (finite-set st es true)))
        ks {:set {:mem (fn [x] [:or (named x) [:and [:not n] (unknown! st 'extra-key? [(:rest m) x] :bool)]])
                  :closed-elems es :closed n :distinct true :elem (second (first es))}}
        some-there (into [:or [:not n]] (map first es))]
    (if (some true? (map first es))
      ks
      (let [c (define! st :bool some-there)]
        (union-of st [[c ks] [[:not c] {:nil true}]])))))

(defn- view-or-nil
  "The keys or vals (proj) of x, a map of unknown size: nil where it holds
  no entry, as (keys {}) is."
  [st x proj]
  (let [held (exists! st (as-view x) {:fn (fn [_] {:bool true})})]
    (union-of st [[held (view-of x proj)] [[:not held] {:nil true}]])))

(defn- core-keys [st _ [a]]
  (lift st (fn [x] (if (:amap x) (view-or-nil st x :keys) (let [m (as-map x)]
                                                      (if (and (:rest m) (contains? m :none))
                                                        (record-keys st m)
                                                        (do (open! m "the keys")
                                                            (or-nil-when-empty st (finite-set st (map (fn [[p k _]] [p k]) (:map m)) true)))))))
        a))

(defn- core-vals [st _ [a]]
  (lift st (fn [x] (if (:amap x) (view-or-nil st x :vals) (let [m (as-map x)]
                                                      (walk! st m "the vals")
                                                      (or-nil-when-empty st (finite-set st (map (fn [[p _ v]] [p v]) (:map m)) false)))))
        a))

(defn- distinct-guarded
  "distinct of guarded elements es in order: each kept when present and
  unequal to every earlier kept element."
  [st es]
  (let [kept (reduce (fn [acc [g v]]
                       (let [g' (conj-f g [:not (member-of st acc v)])]
                         (conj acc [g' v])))
                     [] es)]
    (ordered st kept)))

(defn- core-distinct
  "distinct of a sequence: exact on known-length sequences, a no-op on
  collections already known to be distinct, and a :distinct view step on
  vectors and views of unknown length."
  [st _ [a]]
  (lift st (fn [xs]
             (cond
               (:nil xs) {:vec [] :kind :seq}
               (and (:vec xs) (<= (count (:vec xs)) 1)) (assoc xs :kind :seq)
               (and (guarded-elems xs) (<= (count (guarded-elems xs)) 16))
               (distinct-guarded st (guarded-elems xs))
               (and (:set xs) (:distinct (:set xs)))
               {:set (assoc (dissoc (:set xs) :clj-set :obj :kind) :distinct true)}
               (as-view xs) (step-view st (as-view xs) [:distinct])
               :else (give-up! "distinct of more than one symbolic element")))
        a))

(defn- sort-key
  "The integer key fn value a gives element e.  Keys of other kinds sort
  too, strings and nil among them, in an order this does not hold."
  [st a e]
  (let [k (apply-fn st a [e])]
    (when-not (and (map? k) (contains? k :int)) (give-up! "sort on keys that are not integers"))
    (:int k)))

(defn- sort-rank
  "Element j's rank among guarded elements es of keys ks: how many kept
  elements have a smaller key, or the same key and come before it."
  [st es ks j]
  (define! st :int
    (into [:+ 0]
          (for [k (range (count es)) :when (not= k j)]
            (one-if (conj-f (first (nth es k))
                            (let [kk (nth ks k) kj (nth ks j)]
                              (if (< k j) [:<= kk kj] [:< kk kj]))))))))

(defn- sort-place
  "What place i holds: the element whose rank is i."
  [st es ranks i]
  (reduce (fn [acc j]
            (merge-values st (define! st :bool (conj-f (first (nth es j)) [:= (nth ranks j) i]))
                          (second (nth es j)) acc))
          (second (peek es)) (range (dec (count es)) -1 -1)))

(defn- sorted-by
  "xs sorted by fn value a's integer keys, stably: an element goes to its
  rank, and place i holds the element whose rank is i."
  [st a xs]
  (let [es (cond (:nil xs) []
                 (guarded-elems xs) (vec (guarded-elems xs))
                 :else (give-up! "sort-by of a collection of unknown size or order"))
        ks (mapv (fn [[_ e]] (sort-key st a e)) es)
        n (count es)
        ranks (mapv #(sort-rank st es ks %) (range n))
        kept (define! st :int (into [:+ 0] (map (comp one-if first) es)))
        place #(sort-place st es ranks %)]
    (cond
      (zero? n) {:vec [] :kind :seq}
      (every? (comp true? first) es) {:vec (mapv place (range n)) :kind :seq}
      :else (ordered st (map (fn [i] [(define! st :bool [:< i kept]) (place i)]) (range n))))))

;; sort-by integer keys, of a sequence of known length, the guarded
;; elements a filter kept, or a view of unknown size
(defn- core-sort-by [st _ [a b :as args]]
  (when-not (= 2 (count args)) (give-up! "sort-by with a comparator"))
  (lift st (fn [xs]
             (cond (or (:nil xs) (guarded-elems xs)) (sorted-by st a xs)
                   (as-view xs) (sorted-view st a (as-view xs))
                   :else (give-up! "sort-by of a collection of unknown size or order")))
        b))

(defn- core-sort [st _ [a :as args]]
  (when-not (= 1 (count args)) (give-up! "sort with a comparator"))
  (let [id-fn {:fn (fn [[x]] x) :named [:cfn 'identity]}]
    (lift st (fn [xs]
               (cond
                 (:nil xs) {:vec [] :kind :seq}
                 (guarded-elems xs) (sorted-by st id-fn xs)
                 (and (:set xs) (:interval (:set xs)))
                 (sorted-view st nil (apply range-view (:interval (:set xs))))
                 (and (:set xs) (set-elems st (:set xs)) (<= (count (set-elems st (:set xs))) 16))
                 (let [es (set-elems st (:set xs))
                       ord (if (:distinct (:set xs)) (distinct-guarded st es) (ordered st es))]
                   (sorted-by st id-fn ord))
                 (as-view xs) (sorted-view st nil (as-view xs))
                 :else (give-up! "sort of a collection of unknown size or order")))
          a)))

;; some over a seq of known length: the first element's value that is
;; truthy, an if for each, nil when none is
(defn- some-of-unordered
  "(some f xs) for xs in an order not known, `answers` the [g v] of each element: element
   present when g, f's answer v. The first truthy answer is any one of the truthy answers:
   fresh f_i pick it, the i-th taken when it is truthy, no earlier one was taken, and f_i
   holds or no later one is truthy, so exactly one is taken when any is, and each truthy
   one is taken for some choice of the f_i. nil when none is. An evaluation draws its own
   f_i, unless the set is a variable's own object (obj, token o) and an earlier one over
   it read the same test of each element: one object iterates in one order, so that
   evaluation's choice is this one's (writ-c7d.49).  Elsewhere a term the translation
   repeats (a let inlined) may pick differently in each copy, which claims less."
  [st o answers]
  (let [tfs (mapv (fn [[g v]] (conj-f g (truth v))) answers)
        ts (mapv #(define! st :bool %) tfs)
        k [:picks o tfs]
        fs (or (when o (get @st k))
               (let [fs (mapv (fn [_] (fresh! st :bool)) answers)]
                 (when o (swap! st assoc k fs))
                 fs))
        n (count ts)
        taken (mapv (fn [i]
                      (let [later (reduce conj-f true (for [j (range (inc i) n)] [:not (ts j)]))]
                        (define! st :bool
                          (reduce conj-f (ts i)
                                  (cons (if (true? later) true [:or (fs i) later])
                                        (for [j (range i)] [:not [:and (ts j) (fs j)]]))))))
                    (range n))
        any (define! st :bool (into [:or false] ts))]
    (union-of st (conj (vec (for [i (range n) [g x] (alts (second (nth answers i)))
                                  :when (not (or (:nil x) (false? (:bool x))))]
                              [(conj-f (taken i) (conj-f g (truth x)))
                               (if (contains? x :bool) {:bool true} x)]))
                       [[:not any] {:nil true}]))))

(defn- core-some [st _ [a b]]
  (lift st (fn [xs]
             (cond
               (:nil xs) {:nil true}
               (or (:amap xs) (:seqv xs) (:view xs)) (some-in! st (as-view xs) a)
               (guarded-elems xs) (reduce (fn [acc [g e]]
                                            (let [v (apply-fn st a [e])]
                                              (merge-values st (conj-f g (truth v)) v acc)))
                                          {:nil true} (reverse (guarded-elems xs)))
               ;; a set's elements, in an order not known: the first truthy
               ;; answer is some element's truthy answer, any one of them
               (and (:set xs) (set-elems st (:set xs)))
               (some-of-unordered st (obj (:set xs)) (for [[g e] (set-elems st (:set xs))] [g (apply-fn st a [e])]))
               ;; a range of symbolic bounds, in order: the first truthy answer is
               ;; some element's, as of a set's, so only a test's truth is read
               (:interval (:set xs)) (some-in! st (apply range-view (:interval (:set xs))) a)
               :else (give-up! "some over a collection of unknown size")))
        b))

(defn- core-every? [st _ [a b]]
  (lift st (fn [xs]
             (cond
               (:nil xs) {:bool true}
               (or (:amap xs) (:seqv xs) (:view xs)) {:bool (for-all! st (as-view xs) a)}
               (:vec xs) {:bool (reduce conj-f true (map #(truth (apply-fn st a [%])) (:vec xs)))}
               ;; a map's entries, each a [k v] vector, in no order every? needs
               (:map xs) (do (walk! st xs "every entry")
                             {:bool (reduce conj-f true (for [[p k v] (:map xs)]
                                                          [:or [:not p] (truth (apply-fn st a [{:vec [k v] :kind :vector}]))]))})
               (and (:set xs) (set-elems st (:set xs)))
               {:bool (reduce conj-f true (for [[g e] (set-elems st (:set xs))]
                                            [:or [:not g] (truth (apply-fn st a [e]))]))}
               (:interval (:set xs)) {:bool (for-all! st (apply range-view (:interval (:set xs))) a)}
               :else (give-up! "every? over a collection of unknown size")))
        b))

(defn reduced-whole
  "(reduce a xs): the first element starts it, and over a single element a
  is not called; over none, (a)."
  [st a xs]
  (cond (and (plus? a) (as-view xs)) {:int (view-agg st (as-view xs) :sum)}
        (:nil xs) (give-up! "reduce with no initial value over nothing")
        (and (:vec xs) (seq (:vec xs)))
        (reduce (fn [acc x] (apply-fn st a [acc x])) (first (:vec xs)) (rest (:vec xs)))
        :else (give-up! "reduce with no initial value over a collection of unknown order")))

(defn- ordered-first [st es]
  (reduce (fn [acc [g v]] (merge-values st g v acc)) {:nil true} (reverse es)))

(defn- ordered-last [st es]
  (reduce (fn [acc [g v]] (merge-values st g v acc)) {:nil true} es))

(defn- ordered-rest [st es]
  (ordered st (map-indexed (fn [i [g v]]
                             [(conj-f g (into [:or false] (map first (take i es)))) v])
                           es)))

;; of an opaque value -- a map, a longer collection -- the first
;; element is some value, its count some count
(defn- core-first [st _ [a]]
  (lift st (fn [x] (cond (opaque-seq? x) (opaque-first st x)
                         (:seqv x) (seq-first st x)
                         (and (:set x) (:ordered (:set x))) (ordered-first st (:elems (:set x)))
                         :else (or (first (seq-of x)) {:nil true}))) a))

(defn- core-rest [st _ [a]]
  (lift st (fn [x] (cond (opaque-seq? x) (opaque-rest st x)
                         (:seqv x) (seq-rest st x)
                         (and (:set x) (:ordered (:set x))) (ordered-rest st (:elems (:set x)))
                         :else {:vec (vec (rest (seq-of x))) :kind :seq})) a))

(defn- seq-value
  "(seq x).  Of an opaque value, what its count says: nil when it has none,
  some other truthy value when it has some."
  [st x]
  (cond
    (:seqv x) (let [none (define! st :bool [:= (seq-count x) 0])]
                (union-of st [[none {:nil true}] [[:not none] (assoc-in x [:seqv :kind] :seq)]]))
    (or (:amap x) (:view x))
    (let [some? (exists! st (as-view x) {:fn (fn [_] {:bool true})})]
      (union-of st [[[:not some?] {:nil true}]
                    [some? {:opaque (unknown! st 'seq x :int)}]]))
    (:interval (:set x))
    (let [[lo hi] (:interval (:set x))
          none [:<= hi lo]]
      (union-of st [[none {:nil true}]
                    [[:not none] {:opaque (unknown! st 'seq x :int)}]]))
    (and (:set x) (set-elems st (:set x)))
    (let [es (set-elems st (:set x))
          any? (define! st :bool (into [:or false] (map first es)))]
      (union-of st [[[:not any?] {:nil true}]
                    [any? {:set (dissoc (:set x) :clj-set :kind)}]]))
    (opaque-seq? x)
    (let [none [:= (opaque-count st x) 0]]
      (union-of st [[none {:nil true}]
                    [[:not none] (opaque-seq st x)]]))
    :else (if (seq (seq-of x)) {:vec (seq-of x) :kind :seq} {:nil true})))

(defn- core-seq [st _ [a]] (lift st (fn [x] (seq-value st x)) a))

(defn- core-empty? [st _ [a]]
  (lift st (fn [x]
             (cond
               (:seqv x) {:bool [:= (seq-count x) 0]}
               (and (:view x) (:seqv (:src (:view x)))
                    (every? #(contains? #{:map :map-indexed} (first %)) (:steps (:view x))))
               {:bool [:= (seq-count (:src (:view x))) 0]}
               (or (:amap x) (:view x))
               {:bool [:not (with-pol st (flip-pol (:pol @st :both))
                              #(exists! st (as-view x) {:fn (fn [_] {:bool true})}))]}
               (:interval (:set x)) (let [[lo hi] (:interval (:set x))] {:bool [:<= hi lo]})
               (:set x)
               (let [es (or (set-elems st (:set x)) (give-up! "whether a set of unknown size is empty"))]
                 {:bool [:not (into [:or false] (map first es))]})
               (opaque-seq? x) {:bool [:= (opaque-count st x) 0]}
               ;; a map of guarded entries: empty where none is there
               (:map x) (do (walk! st x "whether it is empty")
                            {:bool [:not (into [:or false] (map first (:map x)))]})
               :else {:bool (empty? (seq-of x))}))
        a))

(defn- count-value
  "(count x)."
  [st x]
  (cond
    (:seqv x) {:int (seq-count x)}
    (:amap x) {:int (view-count st (view-of x :entries))}
    (and (:view x) (:amap (:src (:view x)))) {:int (view-count st x)}
    ;; a vector's elements, mapped: as many as it has
    (and (:view x) (:seqv (:src (:view x)))
         (every? #(contains? #{:map :map-indexed} (first %)) (:steps (:view x))))
    {:int (seq-count (:src (:view x)))}
    (and (:view x) (:seqv (:src (:view x)))) {:int (view-agg st x :count)}
    (:map x) (do (walk! st x "the count")
                 {:int (into [:+ 0] (map (fn [[p _ _]] [:ite p 1 0]) (:map x)))})
    (opaque-seq? x) {:int (opaque-count st x)}
    (:set x) (set-count st x)
    :else {:int (count (seq-of x))}))

(defn- core-count [st _ [a]] (lift st (fn [x] (count-value st x)) a))

(defn- core-cons [st _ [a b]]
  (lift2 st (fn [x ys] {:vec (into [x] (seq-of ys)) :kind :seq}) a b))

(defn- core-concat [st _ args]
  (lazily #(hash-map :vec (vec (mapcat (fn [x] (let [v (lift st identity x)] (seq-of v))) args)) :kind :seq)))

(defn- in-range-or
  "v where formula in holds; past the end, the default c when there is one
  (n is 3), else a throw."
  [st in v n c]
  (if (= 3 n)
    (merge-values st in v c)
    (do (record-throw! st [:not in]) (merge-values st in v :bottom))))

(defn- nth-known
  "(nth x i) of a value whose elements are known, i an integer value."
  [st x i n c]
  (let [k (int-of i)
        ;; nth of a map or a set is not supported: Clojure throws; a seq
        ;; drawn from a set has one, though not one known here
        _ (when (or (:map x) (:amap x) (:mmap x) (:clj-set (:set x))) (throws!))
        xs (seq-of x)
        past (if (= 3 n) c :bottom)]
    (cond
      ;; nth of nil is nil, or the default, at any index
      (:nil x) (if (= 3 n) c {:nil true})
      (integer? k)
      (cond (< -1 k (count xs)) (nth xs k)
            (= 3 n) c
            :else (throws!))
      ;; an unknown index: each position, under k = j
      :else
      (do (when-not (= 3 n)
            (record-throw! st [:not (into [:or false] (for [j (range (count xs))] [:= k j]))]))
          (reduce (fn [acc j] (merge-values st (define! st :bool [:= k j]) (nth xs j) acc))
                  past (reverse (range (count xs))))))))

(defn- nth-value
  "(nth x i), or (nth x i c) when n is 3."
  [st x i n c]
  (cond
    (:seqv x)
    (let [[in v] (seq-nth st x (int-of i))]
      (in-range-or st in v n c))
    ;; a vector's elements mapped, by place or not: the step
    ;; run on the element at that place
    (and (:view x) (:seqv (:src (:view x)))
         (every? #(contains? #{:map :map-indexed} (first %)) (:steps (:view x))))
    (let [[in v0] (seq-nth st (:src (:view x)) (int-of i))
          [_ v] (run-steps st (:steps (:view x)) true v0 {:int (int-of i)})]
      (in-range-or st in v n c))
    :else (nth-known st x i n c)))

(defn- core-nth [st _ [a b c :as args]]
  (lift2 st (fn [x i] (nth-value st x i (count args) c)) a b))

(defn- core-last [st _ [a]]
  (lift st (fn [x] (cond (:seqv x) (seq-last st x)
                         (and (:set x) (:ordered (:set x))) (ordered-last st (:elems (:set x)))
                         (:nil x) {:nil true}
                         :else (or (last (seq-of x)) {:nil true}))) a))

(defn- core-peek [st _ [a]]
  (lift st (fn [x] (cond (and (:seqv x) (= :vector (:kind (:seqv x)))) (seq-last st x)
                         (and (:vec x) (= :vector (:kind x))) (or (peek (:vec x)) {:nil true})
                         (:nil x) {:nil true}
                         :else (give-up! "peek of a value not known to be a vector"))) a))

(def ^:private max-known-slices
  "The longest vector of known elements whose subvec at indexes not known
  is read as each slice that fits: n elements have (n+1)(n+2)/2."
  6)

(defn- slice-fits
  "The formula for 'subvec at i up to j fits n elements'."
  [i j n]
  [:and [:<= 0 i] [:<= i j] [:<= j n]])

(defn- sliced
  "v where subvec at i up to j fits n elements; a throw where it does not."
  [st i j n v]
  (let [ok (slice-fits i j n)]
    (record-throw! st [:not ok])
    (merge-values st (define! st :bool ok) v :bottom)))

(defn- seqv-subvec
  "subvec of a vector of unknown length x: a slice of its base, when the
  elements conj'd after it are all dropped, or x whole."
  [st x i j]
  (let [{:keys [off len sfx]} (:seqv x)
        n (seq-count x)
        ok (slice-fits i j n)]
    (cond
      (and (empty? sfx) (= 0 i) (= len j)) (sliced st i j n x)
      (or (empty? sfx) (forced? st [:or [:not ok] [:<= j len]]))
      (sliced st i j n {:seqv (assoc (:seqv x) :off (fold [:+ off i]) :len (fold [:- j i]) :sfx [])})
      (or (and (= 0 i) (= n j)) (forced? st [:or [:not ok] [:and [:= i 0] [:= j n]]])) (sliced st i j n x)
      :else (give-up! "a subvec of a vector of unknown length that keeps part of what was conj'd after it"))))

(defn- known-subvec
  "subvec of a vector of known elements es; at indexes not known, one
  slice per pair of them that fits, each where i and j are those, and a
  throw where none is."
  [st es i j]
  (let [n (count es)]
    (cond
      (and (integer? i) (integer? j))
      (if (<= 0 i j n) {:vec (subvec es i j) :kind :vector} (throws!))
      (<= n max-known-slices)
      (do (record-throw! st [:not (slice-fits i j n)])
          (union-of st (for [a (range (inc n)) b (range a (inc n))]
                         [(define! st :bool [:and [:= i a] [:= j b]]) {:vec (subvec es a b) :kind :vector}])))
      :else (give-up! "a subvec of a long vector of known elements at an index not known"))))

(defn- no-vector?
  "Is x a list or seq, nil, a set, a map or a scalar: no vector?"
  [x]
  (boolean (or (and (or (:vec x) (:seqv x)) (= :seq (:kind (or (:seqv x) x))))
               (:nil x) (and (:set x) (not= :vector (:kind (:set x)))) (:map x) (:amap x) (:mmap x) (:fn x)
               (contains? x :int) (contains? x :bool)
               (contains? x :const))))

(defn- subvec-value
  "(subvec x i j) of a value x, i and j integer terms: the elements of a
  vector from i up to j, which throws unless 0 <= i <= j <= its count; of
  other than a vector, Clojure throws."
  [st x i j]
  (cond
    (and (:seqv x) (= :vector (:kind (:seqv x)))) (seqv-subvec st x i j)
    (and (:vec x) (= :vector (:kind x))) (known-subvec st (:vec x) i j)
    (no-vector? x) (throws!)
    :else (give-up! "a subvec of a value not known to be a vector or not")))

(defn- core-subvec [st _ [a b c :as args]]
  (when-not (<= 2 (count args) 3) (throws!))
  (lift st (fn [x]
             (if c
               (lift2 st (fn [i j] (subvec-value st x (int-of i) (int-of j))) b c)
               ;; (subvec v i) is up to its count; of other than a vector it throws
               (let [n (cond (:seqv x) (seq-count x) (:vec x) (count (:vec x)) :else 0)]
                 (lift st (fn [i] (subvec-value st x (int-of i) n)) b))))
        a))

(def handlers
  "Each clojure.core fn symbolic evaluation knows that runs no term of
  its own, by name, and its handler: a fn of [st f args]."
  {'+ core-plus, '- core-minus, '* core-times, 'inc core-inc, 'dec core-dec,
   'quot core-division, 'mod core-division, 'rem core-division, 'abs core-abs,
   'bit-shift-left core-shift, 'max core-max, 'min core-min, '< core-compare,
   '<= core-compare, '> core-compare, '>= core-compare, '= core-equals, 'not core-not,
   'boolean core-boolean, 'zero? core-zero?, 'pos? core-pos?, 'neg? core-neg?,
   'even? core-even?, 'odd? core-odd?, 'true? core-true?, 'false? core-true?,
   'identity core-identity, 'hash-set core-hash-set, 'set core-set, 'range core-range,
   'set-intersection core-intersection, 'set-union core-union, 'set-difference core-union,
   'contains? core-contains?, 'set? core-set?, 'conj core-conj, 'disj core-disj, 'into core-into, 'filter core-filter,
   'complement core-complement, 'comp core-comp, 'key core-key, 'val core-val,
   'keep core-keep, 'map core-map, 'mapcat core-map, 'map-indexed core-map-indexed,
   'list core-list, 'vector core-vector, 'vec core-vec, 'vector? core-vector?,
   'nil? core-nil?, 'keyword? core-const?, 'symbol? core-const?, 'string? core-const?,
   'char? core-const?, 'seq? core-seq?, 'boolean? core-boolean?, 'some? core-some?, 'integer? core-integer?,
   'fn? core-fn?, 'sequential? core-sequential?, 'map? core-map?, 'hash-map core-hash-map, 'array-map core-hash-map,
   'assoc core-assoc, 'dissoc core-dissoc, 'merge core-merge, 'repeat core-repeat,
   'zipmap core-zipmap, 'merge-with core-merge-with, 'keys core-keys, 'vals core-vals,
   'distinct core-distinct, 'sort core-sort, 'sort-by core-sort-by, 'some core-some, 'every? core-every?,
   'get core-get, 'first core-first, 'rest core-rest, 'seq core-seq, 'empty? core-empty?,
   'count core-count, 'cons core-cons, 'concat core-concat, 'nth core-nth, 'last core-last,
   'peek core-peek, 'subvec core-subvec, 'writ.prove.term/closed? core-closed?,
   'writ.prove.term/same core-same})
