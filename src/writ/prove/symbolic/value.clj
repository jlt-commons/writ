(ns writ.prove.symbolic.value
  "The values symbolic evaluation runs on, as writ.prove.symbolic
  describes them: merging two under a test, lifting a fn over a value's
  alternatives, and reading a value as a formula, an integer, a map or a
  sequence."
  (:require [writ.kind :as kind]
            [writ.prove.symbolic.state :refer [give-up! conj-all fresh! define! code! conj-f throws! path-used!
                                               on-path unreachable? pruned guarded path-atoms path-contradicts?
                                               fold]]))

(declare merge-values merge-amaps unknown!)

;; --- values ---------------------------------------------------------------------

(defn const? [x] (or (keyword? x) (string? x) (char? x) (symbol? x)))

(defn ctype-of
  "Which kind of constant x is."
  [x]
  (cond (keyword? x) :keyword (string? x) :string (char? x) :char (symbol? x) :symbol))

(defn lit-value [st x]
  (cond
    (nil? x) {:nil true}
    (boolean? x) {:bool x}
    (integer? x) {:int x}
    (const? x) {:const (code! st x) :ctype (ctype-of x)}
    :else (give-up! (str "the literal " (pr-str x)))))

(defn alts
  "A value as guarded alternatives."
  [v]
  (cond (= :bottom v) []
        (:union v) (:union v)
        :else [[true v]]))

(defn shape [v]
  (cond (:int v) :int (contains? v :int) :int
        (contains? v :bool) :bool
        (contains? v :const) :const
        (:nil v) :nil
        (:vec v) [:vec (count (:vec v))]
        (:set v) :set
        (:map v) [:map (mapv second (:map v))]
        (:amap v) [:amap (:base (:amap v))]
        ;; a view merges only with itself, and so does a map read by lookup
        (:view v) [:view v]
        (:mmap v) [:mmap v]
        (contains? v :repeat) [:repeat v]
        (:seqv v) (let [{:keys [base off len sfx]} (:seqv v)] [:seqv base off len (count sfx)])
        (:fn v) :fn
        (contains? v :opaque) :opaque
        :else (give-up! "a value of no known shape")))

(defn set-flags
  "Observable collection flags of a `:set` representation: whether it is a
  Clojure set, whether its elements are deduplicated, whether its elements
  have a known order, and its collection kind."
  [s]
  [(boolean (:clj-set s)) (boolean (:distinct s)) (boolean (:ordered s)) (:kind s)])

(defn- vec-tag
  "When v is a vector headed by a concrete keyword literal, its code; else nil."
  [v]
  (when (and (:vec v) (= :vector (:kind v)) (seq (:vec v)))
    (let [h (first (:vec v))]
      (when (and (= :keyword (:ctype h)) (integer? (:const h)))
        (:const h)))))

(defn- merge-key
  "What must agree for two values to merge into one: their shape, a
  constant's kind so the kinds of an Any stay apart, a vector's sequential
  kind, map-entry flag, and literal keyword tag so vector/seq arms, entries,
  and equal-arity data constructors stay apart, a `:seqv`'s sequential kind,
  a map's open tail, and a set's observable collection flags."
  [v]
  (cond (contains? v :const) [:const (:ctype v)]
        ;; a record's value and a map that holds no other keys stay apart
        (:map v) [:map (mapv second (:map v)) (:rest v)]
        (:set v) [:set (set-flags (:set v))]
        ;; a seq of chars stays apart from a value of any other kind, so
        ;; what each holds is still asked of the one it is
        (contains? v :opaque) [:opaque (:chars v) (:writ.prove.symbolic/orig (meta v))]
        (:vec v) [:vec (count (:vec v)) (:kind v) (boolean (:entry v)) (vec-tag v)]
        (:seqv v) (let [{:keys [base off len sfx kind]} (:seqv v)]
                    [:seqv base off len (count sfx) kind])
        :else (shape v)))

(def ^:dynamic *same*
  "True while comparing with writ.spec/same, where a NaN is the same as
  itself, rather than with =: a record's other entries, rebuilt into a new
  map, are the same as themselves, where = finds a NaN among them unequal."
  false)

(defn ident
  "The formula for 'map value m is the very object a law's variable of
  record type holds' (or a record a map of unknown size or a vector of
  unknown length holds at one place), false where it is not known to be.
  = meets the same object first, so such a map is = to itself whatever its
  other entries hold, a NaN among them.  The mark is kept as
  [formula entries rest]: any change to the entries or the rest -- an
  assoc, a dissoc -- makes a new map, and the mark no longer reads."
  [m]
  (let [[f es r] (:ident m)]
    (if (and (:ident m) (= es (:map m)) (= r (:rest m))) f false)))

(defn own-entry
  "v, what map m gave at key k, marked as the very object m holds there,
  when m is a variable's own object where its formula holds (ident) and
  holds k, a literal, at one entry, present, whose value v is: on Jolt an
  assoc of that object at k returns m itself (writ-c7d.121).  The mark is
  metadata, which = between values does not read, and names m's mark and
  k; an op that makes a value of it does not keep it (unmark)."
  [m k v]
  (let [es (filter (fn [[_ k2 _]] (= k k2)) (:map m))]
    (if (and (:ident m) (not (false? (ident m))) (contains? k :const)
             (every? (fn [[_ k2 _]] (contains? k2 :const)) (:map m))
             (= 1 (count es)) (true? (first (first es))) (identical? v (nth (first es) 2))
             (map? v))
      (vary-meta v assoc ::own [(:ident m) k])
      v)))

(defn own-entry?
  "Is v marked as the object map m holds at key k (own-entry), m still the
  object it was marked from?"
  [m k v]
  (boolean (and (:map m) (:ident m) (not (false? (ident m)))
                (some? (meta v)) (= [(:ident m) k] (::own (meta v))))))

(defn marks
  "The own-entry marks of values vs, each at its top: what tells apart two
  values = to each other, one an entry read and the other a value made
  anew, which a memo of what is computed of them must not take for one.
  A mark deeper in a value is never read: a lookup unmarks what it takes
  out, and marks it again only from the map it reads (own-entry)."
  [vs]
  (mapv #(::own (meta %)) vs))

(defn unmark
  "v without own-entry's mark: a value an op made, not an entry read."
  [v]
  (if (::own (meta v)) (vary-meta v dissoc ::own) v))

(defn identified
  "Map value m marked as the variable's own object where formula f holds."
  [m f]
  (if (false? f) (dissoc m :ident) (assoc m :ident [f (:map m) (:rest m)])))

(defn self-equal?
  "Is value v = to itself, whatever its parts hold: no map in it that may
  hold keys it does not name, unless the map is known to be one object (a
  NaN among its other entries is unequal to itself once they are copied
  into a new map).  Under writ.spec/same every value is.  A shape whose
  parts are not all in view is taken not to be."
  [v]
  (or *same*
      (cond
        (= :bottom v) true
        (or (contains? v :int) (contains? v :bool) (contains? v :const) (:nil v) (contains? v :opaque)) true
        (:map v) (and (or (nil? (:rest v)) (true? (ident v)))
                      (every? (fn [[_ k x]] (and (self-equal? k) (self-equal? x))) (:map v)))
        (:vec v) (every? self-equal? (:vec v))
        (:union v) (every? (comp self-equal? second) (:union v))
        (:set v) (boolean (and (:elems (:set v)) (every? (comp self-equal? second) (:elems (:set v)))))
        (:amap v) (every? (fn [[_ k _ w]] (and (self-equal? k) (self-equal? w))) (:stores (:amap v)))
        (:seqv v) (and (every? self-equal? (:sfx (:seqv v)))
                       (every? (fn [[_ _ w]] (self-equal? w)) (:writes (:seqv v))))
        :else false)))

(defn give-up-on-nan!
  "Give up on a collection whose elements (keys, values) of type ty may be
  ##NaN itself: a NaN is never = to itself, and this evaluation takes a
  part of a value to be = to itself."
  [& tys]
  (when (some kind/nan-type? tys)
    (give-up! (str "a collection of " (pr-str (first (filter kind/nan-type? tys))) ", which may hold a NaN"))))

(defn- merge-maps
  "Two maps with the same keys, merged under c entry by entry."
  [st c a b]
  (when (not= (:rest a) (:rest b)) (give-up! "two maps, one holding keys its record does not name"))
  (cond-> {:map (mapv (fn [[p k v] [q _ w]]
                        [(define! st :bool [:or [:and c p] [:and [:not c] q]]) k (merge-values st c v w)])
                      (:map a) (:map b))}
    (:rest a) (assoc :rest (:rest a))
    ;; one rest is one record's other keys, and whether it holds any
    (and (contains? a :none) (= (:none a) (:none b))) (assoc :none (:none a))
    ;; the variable's own object on either side, where it is
    (or (ident a) (ident b))
    (identified (let [ia (ident a) ib (ident b)]
                  [:or (conj-f c ia) (conj-f [:not c] ib)]))))

(defn- merge-consts
  "Two constants merged under c, of their kind when both are of one."
  [st c a b]
  (cond-> {:const (define! st :int [:ite c (:const a) (:const b)])}
    (and (:ctype a) (= (:ctype a) (:ctype b))) (assoc :ctype (:ctype a))))

(defn elem-tmpls
  "Values such that each element of set s is shaped like one of them, or
  nil when that is not known."
  [s]
  (cond (:elems s) (mapv second (:elems s))
        (:interval s) [{:int 0}]
        (contains? s :tmpls) (:tmpls s)
        (:elem s) [(:elem s)]
        :else nil))

(defn tmpls-of
  "The elem-tmpls of a set of the elements of sets of elem-tmpls as and bs."
  [as bs]
  (when (and as bs) (conj-all (vec as) bs)))

(defn- merge-sets
  "Two sets merged under c."
  [c sa sb]
  (let [elems (when (and (:elems sa) (:elems sb))
                (vec (concat (for [[g v] (:elems sa)] [(conj-f c g) v])
                             (for [[g v] (:elems sb)] [(conj-f [:not c] g) v]))))]
    {:set (cond-> {:mem (fn [x] [:or [:and c ((:mem sa) x)] [:and [:not c] ((:mem sb) x)]])
                   :elems elems
                   :distinct (and (:distinct sa) (:distinct sb))
                   :clj-set (and (:clj-set sa) (:clj-set sb))
                   :tmpls (tmpls-of (elem-tmpls sa) (elem-tmpls sb))
                   :elem (or (:elem sa) (:elem sb))}
            (and (:ordered sa) (:ordered sb) elems) (assoc :ordered true)
            (and (:kind sa) (= (:kind sa) (:kind sb))) (assoc :kind (:kind sa)))}))

(defn- merge-opaque
  "Merge two opaque values under c, preserving shared sequence and element-type metadata."
  [st c a b]
  (let [v (cond-> {:opaque (define! st :int [:ite c (:opaque a) (:opaque b)])}
            (and (:seq a) (:seq b)) (assoc :seq true)
            (and (or (:seq a) (:seqable a)) (or (:seq b) (:seqable b))) (assoc :seqable true)
            (and (contains? a :elem-ty) (contains? b :elem-ty) (= (:elem-ty a) (:elem-ty b)))
            (assoc :elem-ty (:elem-ty a))
            (:chars a) (assoc :chars true))]
    (if (:writ.prove.symbolic/orig (meta a)) (with-meta v (meta a)) v)))

(defn- merge-shaped
  "Merge two values of one shape under c, by that shape."
  [st c a b]
  (case (shape a)
    :int {:int (define! st :int [:ite c (:int a) (:int b)])}
    :const (merge-consts st c a b)
    :bool {:bool (define! st :bool [:or [:and c (:bool a)] [:and [:not c] (:bool b)]])}
    :nil a
    :opaque (merge-opaque st c a b)
    :set (merge-sets c (:set a) (:set b))
    ;; the same named fn either way is that fn
    :fn (if (and (:named a) (= (:named a) (:named b))) a (give-up! "a fn value chosen by a test"))
    (cond-> {:vec (mapv #(merge-values st c %1 %2) (:vec a) (:vec b))}
      (and (:kind a) (= (:kind a) (:kind b))) (assoc :kind (:kind a))
      (and (:entry a) (:entry b)) (assoc :entry true))))

(defn- merge-seqv
  "Two vectors of unknown length with the same slice, merged under c."
  [st c a b]
  (let [sa (:seqv a) sb (:seqv b)
        wa (:writes sa) wb (:writes sb)
        n (count (take-while true? (map = wa wb)))
        guard (fn [g ws] (map (fn [[h k v]] [(conj-f g h) k v]) ws))
        ws (when (or (seq wa) (seq wb))
             (vec (concat (take n wa) (guard c (drop n wa)) (guard [:not c] (drop n wb)))))]
    {:seqv (cond-> (assoc sa :sfx (mapv #(merge-values st c %1 %2) (:sfx sa) (:sfx sb)))
             ws (assoc :writes ws)
             (not= (:kind sa) (:kind sb)) (dissoc :kind)
             (not (and (:distinct sa) (:distinct sb))) (dissoc :distinct))}))

(defn- merge-same
  "Merge two values of one shape under formula c."
  [st c a b]
  (cond
    (= a b) a
    (:map a) (merge-maps st c a b)
    (:amap a) (merge-amaps st c a b)
    (:seqv a) (merge-seqv st c a b)
    (contains? a :const) (merge-consts st c a b)
    :else (merge-shaped st c a b)))

(defn union-of
  "A value from guarded alternatives, alternatives of one shape merged."
  [st gvs]
  (let [gvs (for [[g v] gvs
                  [g2 v2] (alts v)
                  :let [g* (conj-f g g2)]
                  :when (not (false? g*))]
              [g* v2])]
    (cond
      (empty? gvs) :bottom
      (= 1 (count gvs)) (second (first gvs))
      :else
      (let [groups (vals (group-by (comp merge-key second) gvs))
            merged (for [g groups]
                     (reduce (fn [[ga va] [gb vb]]
                               [[:or ga gb] (merge-same st ga va vb)])
                             g))]
        (if (= 1 (count merged))
          (second (first merged))
          {:union (vec merged)})))))

(defn merge-values
  "The value that is a when c holds and b otherwise."
  [st c a b]
  (cond
    (true? c) a
    (false? c) b
    (= :bottom a) b
    (= :bottom b) a
    (and (not (:union a)) (not (:union b)) (= (merge-key a) (merge-key b))) (merge-same st c a b)
    :else (union-of st (concat (for [[g v] (alts a)] [(conj-f c g) v])
                               (for [[g v] (alts b)] [(conj-f [:not c] g) v])))))

(defn lift
  "Apply f to each alternative of v, merging the results; an alternative
  on which Clojure throws is never taken, and the throw is noted."
  [st f v]
  (if (:union v)
    (let [atoms (path-atoms st (:path @st))
          live (filterv (fn [[g _]] (not (path-contradicts? atoms g))) (:union v))]
      (when (< (count live) (count (:union v))) (path-used! st))
      (union-of st (mapv (fn [[g x]] [g (on-path st g #(pruned st (fn [] (guarded st f x))))]) live)))
    (if (= :bottom v) :bottom (guarded st f v))))

(defn lift2 [st f a b]
  (lift st (fn [x] (lift st (fn [y] (f x y)) b)) a))

(defn truth
  "The formula for 'v is truthy'."
  [v]
  (cond
    (= :bottom v) true
    (:union v) (let [ds (for [[g x] (:union v)
                              :let [t (conj-f g (truth x))]
                              :when (not (false? t))]
                          t)]
                 (cond (some true? ds) true
                       (empty? ds) false
                       (= 1 (count ds)) (first ds)
                       :else (into [:or] ds)))
    (contains? v :bool) (:bool v)
    (:nil v) false
    :else true))

(defn int-of
  "The integer of v; arithmetic on anything else throws in Clojure.  A
  value of more than one kind is for the caller to take apart (lift)."
  [v]
  (cond (contains? v :int) (:int v)
        (:union v) (give-up! "arithmetic on a value of more than one kind")
        (contains? v :opaque) (give-up! "arithmetic on a value of type Any")
        :else (throws!)))

(defn fresh-like
  "A value shaped like v, of fresh variables the solver may choose."
  [st v]
  (when (or (:map v) (:amap v) (:seqv v) (:view v)) (give-up! "a set of collections of unknown size"))
  (if (contains? v :const)
    (cond-> {:const (fresh! st :int)} (:ctype v) (assoc :ctype (:ctype v)))
  (case (shape v)
    :int {:int (fresh! st :int)}
    :const (cond-> {:const (fresh! st :int)} (:ctype v) (assoc :ctype (:ctype v)))
    :bool {:bool (fresh! st :bool)}
    :nil v
    :opaque {:opaque (fresh! st :int)}
    :set (give-up! "a set of sets")
    :fn (give-up! "a set of fns")
    (cond-> {:vec (mapv #(fresh-like st %) (:vec v))}
      (:entry v) (assoc :entry true)))))

(defn guarded-elems
  "The guarded elements of a seq whose order is known, or nil."
  [v]
  (cond (:vec v) (mapv (fn [x] [true x]) (:vec v))
        (and (:set v) (:ordered (:set v))) (:elems (:set v))
        :else nil))

(defn one-if [c] (if (true? c) 1 (if (false? c) 0 [:ite c 1 0])))

(defn ranks
  "Each element's place among the kept ones: how many kept elements come
  before it."
  [es]
  (mapv (fn [i] (into [:+ 0] (map (comp one-if first) (take i es)))) (range (count es))))

(defn forced?
  "Does formula c hold wherever the evaluation reaches the current path:
  is the path with c false one no model reaches?"
  [st c]
  (or (true? c)
      (and (not (false? c)) (= :unsat (on-path st [:not c] #(unreachable? st)))
           (do (path-used! st) true))))

(defn named!
  "Give up on key k of a record's value when its record does not name it:
  the keys it does not name may hold it.  A key that is no named key as a
  term, such as a variable of (Or \"c1\" \"c2\") looked up in a record of
  those keys, is named when the path forces it to equal one of them,
  same-key giving the formula for two keys being equal."
  [st m k same-key]
  (when (and (:rest m) (not-any? #(= k (second %)) (:map m))
             (not (forced? st (into [:or false] (for [[_ k2 _] (:map m)] (same-key st k k2))))))
    (give-up! "a key a record does not name")))

(defn open!
  "Give up on walking every entry of a record's value."
  [m what]
  (when (:rest m) (give-up! (str what " of a record, which may hold keys it does not name"))))

(defn note-walk!
  "Note that a walk of a record's value, here, is exact where formula n
  holds (:walks): only on the path the evaluation is on, where the walk's
  value is used, so a walk on a branch not taken asks nothing."
  [st n]
  (let [p (:path @st)]
    (swap! st update :walks conj (if (empty? p) n [:=> (into [:and] p) n]))))

(defn obj
  "The token of set s when it is a law variable's own object, its
  elements as they were made, else nil.  One object iterates in one order
  however often it is walked, so (some f s) picks the same element each
  time; an equal set built anew may not (on Jolt (set s) is a new object,
  and hash collisions keep the order elements went in).  An op that makes
  a set of s makes new elements, which the mark then no longer reads."
  [s]
  (let [[t es] (:obj s)]
    (when (and t (= es (:elems s))) t)))

(defn set-elems
  "The guarded elements of set s, or nil when they are not known.  The
  keys of a record's value (:closed-elems) are its named keys where it
  holds no others: taken so only where walk! may note that."
  [st s]
  (or (:elems s)
      (when (and (contains? s :closed-elems) (:walks @st))
        (note-walk! st (:closed s))
        (:closed-elems s))))

(defn walk!
  "Before walking every entry of map m: a record's value may hold keys it
  does not name, so where the hypothesis or goal being evaluated takes
  note (:walks, a set, in st), the walk is of the keys it names, and that
  it holds no others (:none) is what it rests on: a hypothesis then says
  its value only where that holds, and a goal asks for it too.  Elsewhere
  the walk gives up, as open! does."
  [st m what]
  (when (:rest m)
    (if (and (contains? m :none) (:walks @st))
      (note-walk! st (:none m))
      (open! m what))))

(defn as-map
  "A map value, nil as the empty map; anything else is outside."
  [x]
  (cond (:map x) x
        (:nil x) {:map []}
        :else (give-up! "a map operation on a value that is not a map")))

(defn amap-store
  "m with key k in it when p holds, holding v."
  [m k p v]
  (update-in m [:amap :stores] conj [true k p v]))

(defn- merge-amaps
  "Two maps over one base, merged under c: the stores they share, then
  each one's own under its side of c."
  [_ c a b]
  (let [sa (:stores (:amap a)) sb (:stores (:amap b))
        n (count (take-while true? (map = sa sb)))
        guard (fn [g ss] (map (fn [[h k p v]] [(conj-f g h) k p v]) ss))]
    (assoc-in a [:amap :stores] (vec (concat (take n sa) (guard c (drop n sa)) (guard [:not c] (drop n sb)))))))

(defn seq-of
  "The elements of a seqable value, as a vector of values; nil has none,
  and a number, keyword or boolean is not seqable, so Clojure throws."
  [v]
  (cond (= :bottom v) (throws!)
        (:vec v) (:vec v)
        (:nil v) []
        (:set v) (give-up! "the order of a set's elements")
        (contains? v :opaque) (give-up! "the elements of a value of type Any")
        (:map v) (give-up! "the order of a map's entries")
        (:amap v) (give-up! "the entries of a map of unknown size")
        (or (:seqv v) (:view v)) (give-up! "every element of a vector of unknown length, in order")
        ;; a string is a seq of its chars
        (and (contains? v :const) (contains? #{nil :string} (:ctype v))) (give-up! "the characters of a string")
        (or (contains? v :int) (contains? v :bool) (contains? v :const) (:fn v)) (throws!)
        :else (give-up! "the elements of a value not known to be a sequence")))

(defn opaque? [v] (contains? v :opaque))

(defn opaque-seq?
  "Is v a value whose elements are not modelled: an opaque one, or a
  string, a seq of its chars?"
  [v]
  (or (opaque? v) (= :string (:ctype v))))

(defn- proven-opaque-seq?
  "Is opaque value v guaranteed on the current path to be seqable and countable:
  already known to be a seq (:seq) or seqable (:seqable), or forced on the
  current path to satisfy sequential?, vector?, seq?, map?, or set??"
  [st v]
  (or (:seq v)
      (:seqable v)
      (let [unknowns (:unknowns @st)
            preds (keep #(get unknowns [% v]) '[sequential? vector? seq? map? set?])]
        (boolean (and (seq preds)
                      (forced? st (into [:or false] preds)))))))

(defn check-opaque-seq!
  "Under :total, require opaque value v (when not a string) to be proven
  seqable/countable on the current path before applying sequence op, else give up."
  [st op v]
  (when (and (:total @st) (opaque? v) (not (proven-opaque-seq? st v)))
    (give-up! (str op " on a value of type Any"))))

(defn- decided
  "A comparison of two literal integers, decided: [:> 4 0] is true, so an
  if on it runs one branch."
  [[op a b :as f]]
  (let [a (fold a) b (fold b)]
    (if (and (integer? a) (integer? b) (contains? #{:< :<= :> :>= :=} op))
      (case op :< (< a b) :<= (<= a b) :> (> a b) :>= (>= a b) := (= a b))
      f)))

(defn num-test
  "The formula of a numeric test of vs.  On an opaque value -- a double, or
  a value it throws on -- the test is some boolean the solver may choose:
  that only adds models, so a formula valid over them holds.  Under :total
  an opaque value may be a collection or other non-number that throws, so
  the check gives up."
  [st op vs f]
  (if (some opaque? vs)
    (if (:total @st) (give-up! (str op " on a value of type Any")) (unknown! st op vs :bool))
    (decided (f))))

(defn compare-int [op a b]
  [op (int-of a) (int-of b)])

(defn literal-ite?
  "Is integer term t a choice among at most 16 literals: an :ite tree
  whose leaves are all integers?"
  [t]
  (letfn [(leaves [t] (cond (integer? t) 1
                            (and (vector? t) (= :ite (first t)) (= 4 (count t)))
                            (let [a (leaves (nth t 2)) b (leaves (nth t 3))]
                              (when (and a b) (+ a b)))
                            :else nil))]
    (and (vector? t) (= :ite (first t))
         (when-let [n (leaves t)] (<= n 16)))))

(defn through-defs
  "Integer term t with each variable merging introduced replaced by its
  definition, through :ite trees up to 24 steps deep."
  ([st t] (through-defs st t 24))
  ([st t depth]
   (cond
     (zero? depth) t
     (symbol? t) (if-let [d (get-in @st [:def-of t])] (through-defs st d (dec depth)) t)
     (and (vector? t) (= :ite (first t)) (= 4 (count t)))
     [:ite (nth t 1) (through-defs st (nth t 2) (dec depth)) (through-defs st (nth t 3) (dec depth))]
     :else (fold t))))

(defn scale-ite
  "The :ite tree t of literals with each leaf multiplied by term x."
  [t x]
  (if (integer? t) [:* t x] [:ite (nth t 1) (scale-ite (nth t 2) x) (scale-ite (nth t 3) x)]))

(defn- concrete-coll
  "make of the concrete elements xs, or :writ.prove.symbolic/none when one
  of them is none, or when make is nil: the collection's kind is not known."
  [make xs]
  (if (or (nil? make) (some #{:writ.prove.symbolic/none} xs))
    :writ.prove.symbolic/none
    (make xs)))

(defn- concrete-set
  "The Clojure value of set value s, walk giving its elements': a set, or a
  filtered seq in its order.  A seq whose order is not known is no one
  value, nor is a set with an element that may not be there."
  [walk {:keys [elems clj-set ordered kind]}]
  (if (and elems (or clj-set ordered) (every? (comp true? first) elems))
    (concrete-coll (cond clj-set set (= :vector kind) identity :else #(apply list %))
                   (mapv (comp walk second) elems))
    :writ.prove.symbolic/none))

(defn concrete
  "The Clojure value of a symbolic value made only of literals, or :writ.prove.symbolic/none."
  [st v]
  (let [by-code (into {} (map (fn [[c k]] [k c])) (:codes @st))]
    ((fn walk [v]
       (cond
         ;; a throw, or anything else that is no value's description
         (not (map? v)) :writ.prove.symbolic/none
         (and (contains? v :int) (integer? (:int v))) (:int v)
         (and (contains? v :bool) (boolean? (:bool v))) (:bool v)
         (and (contains? v :const) (contains? by-code (:const v))) (by-code (:const v))
         (:nil v) nil
         ;; str, pr-str and = on a coll see a vector from a seq, so a
         ;; value of unknown kind is no one value
         (:vec v) (concrete-coll (case (:kind v) :vector identity :seq #(apply list %) nil)
                                 (mapv walk (:vec v)))
         (:set v) (concrete-set walk (:set v))
         :else :writ.prove.symbolic/none))
     v)))

(defn unknown!
  "What op answers of v, where the model does not know: a fresh variable of
  kind the solver may choose, the same one each time op is asked of the same
  value -- (vector? x) in a hypothesis and in the code are one answer, as an
  uninterpreted fn's are (Ackermann)."
  [st op v kind]
  (let [k [op v]]
    ;; an answer already given may be false, so look it up by presence
    (if (contains? (:unknowns @st) k)
      (get-in @st [:unknowns k])
      (let [x (fresh! st kind)]
        (swap! st assoc-in [:unknowns k] x)
        x))))

(defn kind-is?
  "The formula for 'v is a vector'.  Where that is not known -- a sequence
  of unknown kind, an opaque value -- it is a boolean the solver may
  choose, which only adds models."
  [st v]
  (cond
    (:vec v) (if-let [vk (:kind v)] (= :vector vk) (unknown! st 'vector? v :bool))
    (:seq v) false
    (contains? v :opaque) (unknown! st 'vector? v :bool)
    :else false))

(defn sequential-value? [st v]
  (cond (:vec v) true
        ;; a seq drawn from a set -- a range, a filter, a map's keys -- is one; a set is not
        (:set v) (not (:clj-set (:set v)))
        (:seq v) true
        (contains? v :opaque) (unknown! st 'sequential? v :bool)
        :else false))

(defn map-value? [st v]
  (cond (contains? v :opaque) (unknown! st 'map? v :bool)
        :else false))

(defn chars?
  "Is v a string, or a seq of a string's chars?"
  [v]
  (or (= :string (:ctype v)) (boolean (:chars v))))

(defn opaque-count
  "The count of opaque v: some count, the same each time, never negative.
  Its emptiness, and whether its seq is nil, are read off it."
  [st v]
  (or (get-in @st [:unknowns ['count v]])
      (let [c (unknown! st 'count v :int)]
        (swap! st update :defs conj [:<= 0 c])
        c)))

(defn opaque-rest
  "The rest of opaque v: a seq, never nil and never a vector, one shorter
  than v unless v is empty.  The same value each time it is asked for."
  [st v]
  (or (get-in @st [:unknown-values ['rest v]])
      (let [r (cond-> {:opaque (unknown! st 'rest v :int) :seq true} (chars? v) (assoc :chars true))
            n (opaque-count st v)]
        (swap! st assoc-in [:unknown-values ['rest v]] r)
        (swap! st update :defs conj [:= (opaque-count st r) [:ite [:= n 0] 0 [:- n 1]]])
        r)))

(defn opaque-seq
  "The seq of opaque v where it has elements."
  [st v]
  (cond-> {:opaque (unknown! st 'seq v :int) :seq true} (chars? v) (assoc :chars true)))

;; --- linear terms, for the images of sets --------------------------------------

(defn- lin
  "{:c n :m {atom k}} for a linear solver term, or nil."
  [t]
  (cond
    (integer? t) {:c t :m {}}
    (symbol? t) {:c 0 :m {t 1}}
    (and (vector? t) (= :+ (first t))) (reduce (fn [a b] (when (and a b) {:c (+ (:c a) (:c b)) :m (merge-with + (:m a) (:m b))}))
                                               {:c 0 :m {}} (map lin (rest t)))
    (and (vector? t) (= :- (first t)))
    (let [[x & ys] (map lin (rest t))]
      (when (and x (every? some? ys))
        (if (empty? ys)
          {:c (- (:c x)) :m (into {} (map (fn [[k v]] [k (- v)])) (:m x))}
          (reduce (fn [a b] {:c (- (:c a) (:c b)) :m (merge-with + (:m a) (into {} (map (fn [[k v]] [k (- v)])) (:m b)))})
                  x ys))))
    (and (vector? t) (= :neg (first t))) (when-let [x (lin (second t))]
                                           {:c (- (:c x)) :m (into {} (map (fn [[k v]] [k (- v)])) (:m x))})
    (and (vector? t) (= :* (first t)) (integer? (second t)))
    (when-let [x (lin (nth t 2))]
      (let [k (second t)] {:c (* k (:c x)) :m (into {} (map (fn [[a v]] [a (* k v)])) (:m x))}))
    :else {:c 0 :m {t 1}}))

(defn- mentions? [t syms]
  (boolean (some syms (tree-seq coll? seq t))))

(defn offset
  "Term r is e plus a term free of the element's variables es: that term,
  or nil."
  [r e es]
  (when-let [{:keys [c m]} (lin r)]
    (when (and (= 1 (get m e)) (not-any? #(mentions? % es) (keys (dissoc m e))))
      (into [:+ c] (for [[a k] (dissoc m e) :when (not (zero? k))] [:* k a])))))

(defn rebuild
  "A value shaped like v whose parts are the terms ts, in order."
  [v ts]
  (let [ts (atom ts)
        take! (fn [] (let [t (first @ts)] (swap! ts rest) t))]
    ((fn walk [x]
       (cond (contains? x :int) {:int (take!)}
             (contains? x :const) (assoc x :const (take!))
             (:vec x) (assoc x :vec (mapv walk (:vec x)))
             :else x))
     v)))

(defn substitute
  "Formula f with symbols replaced by terms, as m says."
  [f m]
  (cond (symbol? f) (get m f f)
        (vector? f) (mapv #(substitute % m) f)
        :else f))
