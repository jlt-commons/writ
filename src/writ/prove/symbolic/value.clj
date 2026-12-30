(ns writ.prove.symbolic.value
  "The values symbolic evaluation runs on, and the state it keeps.

  The state: fresh variables and their definitions, constant codes, the
  path the evaluation is on and the throws noted on it.  The values, as
  writ.prove.symbolic describes them: merging two under a test, lifting a
  fn over a value's alternatives, the uninterpreted fns a map of unknown
  size and a vector of unknown length are built of, and the value of a
  variable of each type."
  (:require [writ.kind :as kind]
            [writ.solve :as solve]
            [writ.work :as work]))

(declare elem-tmpls tmpls-of merge-values record-field-type within! template amap-of merge-amaps seqv-of var-value fold unknown! opaque?)

(defn give-up! [why]
  (throw (ex-info (str "outside symbolic evaluation: " why) {:writ.prove.symbolic/outside why})))

(defn step!
  "Spend a step of the law's allowance, giving up once it is gone, as
  rewriting and the solver run out.  A walk of a term steps at each node."
  []
  (when (work/spend! 1)
    (throw (ex-info "outside symbolic evaluation: out of steps"
                    {:writ.prove.symbolic/outside "out of steps" :writ.prove.symbolic/spent true}))))

;; --- state: fresh names, definitions and constant codes -------------------------


(defn conj-all
  "v with xs added at its end, a conj each: into would make a transient of
  the whole of v, and on jolt that copies it."
  [v xs]
  (reduce conj v xs))

(defn state []
  (atom {:n 0 :defs [] :decls {} :codes {} :memo {} :path [] :throws []}))

(def ^:private max-vars
  "How many variables one goal's evaluation may make before it gives up:
  a value of unknown shape taken apart level by level multiplies its
  alternatives, and the formula it grows would swamp the solver anyway."
  20000)

(defn fresh! [st kind]
  (let [n (:n @st)
        _ (when (>= n max-vars)
            (throw (ex-info "outside symbolic evaluation: too large a formula"
                            {:writ.prove.symbolic/outside "too large a formula" :writ.prove.symbolic/spent true})))
        s (symbol (str "%" (name kind) n))]
    (swap! st #(-> % (update :n inc) (assoc-in [:decls s] kind)))
    s))

(defn define!
  "A fresh variable standing for integer term or formula e."
  [st kind e]
  (step!)
  (if (or (symbol? e) (integer? e) (boolean? e))
    e
    (let [v (fresh! st kind)]
      (swap! st #(-> % (update :defs conj (if (= :int kind) [:= v e] [:iff v e]))
                     (assoc-in [:def-of v] e)))
      v)))

(defn- interval-add [[a b] [c d]]
  [(when (and a c) (+ a c)) (when (and b d) (+ b d))])

(defn- interval-neg [[a b]]
  [(when b (- b)) (when a (- a))])

(defn- lo-of [xs] (when (every? some? xs) (apply min xs)))

(defn- hi-of [xs] (when (every? some? xs) (apply max xs)))

(defn- interval-scale
  "[lo hi] of k times a term in [a b], k a literal."
  [k [a b]]
  (if (integer? k)
    (if (neg? k) [(when b (* k b)) (when a (* k a))] [(when a (* k a)) (when b (* k b))])
    [nil nil]))

(defn- interval-min [[a b] [c d]]
  [(lo-of [a c]) (cond (and b d) (min b d) b b :else d)])

(defn- interval-max [[a b] [c d]]
  [(cond (and a c) (max a c) a a :else c) (hi-of [b d])])

(defn- interval-op
  "[lo hi] of the term op applies to integer terms xs, iv giving theirs."
  [iv op xs]
  (case op
    :+ (reduce interval-add [0 0] (map iv xs))
    :- (if (next xs) (reduce interval-add (iv (first xs)) (map (comp interval-neg iv) (rest xs))) (interval-neg (iv (first xs))))
    :neg (interval-neg (iv (first xs)))
    :* (let [[k u] xs] (interval-scale k (iv u)))
    :ite (let [[a b] (iv (nth xs 1)) [c d] (iv (nth xs 2))] [(lo-of [a c]) (hi-of [b d])])
    :min (interval-min (iv (first xs)) (iv (second xs)))
    :max (interval-max (iv (first xs)) (iv (second xs)))
    :mod (let [k (second xs)] (if (pos? k) [0 (dec k)] [(inc k) 0]))
    [nil nil]))

(defn interval
  "[lo hi] an integer term lies in, nil for no bound on that side: from
  its literals, the bounds its variables are known to have, and the
  definitions of the variables merging introduced."
  [st t]
  (let [iv #(interval st %)]
    (cond
      (integer? t) [t t]
      (symbol? t) (if-let [d (get-in @st [:def-of t])]
                    (iv d)
                    (get-in @st [:bounds t] [nil nil]))
      (vector? t)
      (let [[op & xs] t]
        (interval-op iv op xs))
      :else [nil nil])))

(defn code!
  "The integer code of a constant literal: distinct literals, distinct codes."
  [st c]
  (or (get-in @st [:codes c])
      (let [k (- -1000000 (count (:codes @st)))]
        (swap! st assoc-in [:codes c] k)
        k)))

;; --- values ---------------------------------------------------------------------

(defn const? [x] (or (keyword? x) (string? x) (char? x) (symbol? x)))

(defn- ctype-of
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

(defn conj-f [a b]
  (cond (true? a) b (true? b) a (or (false? a) (false? b)) false :else [:and a b]))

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

(defn- merge-key
  "What must agree for two values to merge into one: their shape, a
  constant's kind so the kinds of an Any stay apart, a map's open tail,
  and a set's observable collection flags."
  [v]
  (cond (contains? v :const) [:const (:ctype v)]
        ;; a record's value and a map that holds no other keys stay apart
        (:map v) [:map (mapv second (:map v)) (:rest v)]
        (:set v) [:set (set-flags (:set v))]
        ;; a seq of chars stays apart from a value of any other kind, so
        ;; what each holds is still asked of the one it is
        (contains? v :opaque) [:opaque (:chars v)]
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

(defn- identified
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
        (:seqv v) (every? self-equal? (:sfx (:seqv v)))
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

(defn- merge-shaped
  "Merge two values of one shape under c, by that shape."
  [st c a b]
  (case (shape a)
    :int {:int (define! st :int [:ite c (:int a) (:int b)])}
    :const (merge-consts st c a b)
    :bool {:bool (define! st :bool [:or [:and c (:bool a)] [:and [:not c] (:bool b)]])}
    :nil a
    :opaque (cond-> {:opaque (define! st :int [:ite c (:opaque a) (:opaque b)])}
              (and (:seq a) (:seq b)) (assoc :seq true)
              (:chars a) (assoc :chars true))
    :set (merge-sets c (:set a) (:set b))
    ;; the same named fn either way is that fn
    :fn (if (and (:named a) (= (:named a) (:named b))) a (give-up! "a fn value chosen by a test"))
    (cond-> {:vec (mapv #(merge-values st c %1 %2) (:vec a) (:vec b))}
      (and (:kind a) (= (:kind a) (:kind b))) (assoc :kind (:kind a)))))

(defn- merge-same
  "Merge two values of one shape under formula c."
  [st c a b]
  (cond
    (= a b) a
    (:map a) (merge-maps st c a b)
    (:amap a) (merge-amaps st c a b)
    (:seqv a) (let [sa (:seqv a) sb (:seqv b)]
                {:seqv (cond-> (assoc sa :sfx (mapv #(merge-values st c %1 %2) (:sfx sa) (:sfx sb)))
                         (not= (:kind sa) (:kind sb)) (dissoc :kind)
                         (not (and (:distinct sa) (:distinct sb))) (dissoc :distinct))})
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

(defn throws!
  "Clojure throws here: arithmetic on nil, first of a number."
  []
  (throw (ex-info "throws" {:writ.prove.symbolic/throws true})))

(defn record-throw!
  "Note that evaluation throws when formula g holds on the current path."
  [st g]
  (when-not (false? g)
    (swap! st update :throws conj (reduce conj-f g (:path @st)))))

(defn path-mark
  "How often the evaluation has left a value out because the path it is on
  rules it out: what is computed while this grows is true only on that
  path (facts!)."
  [st]
  (:path-used @st 0))

(defn- path-used! [st] (swap! st update :path-used (fnil inc 0)))

(defn facts!
  "Add formulas fs to the definitions the formula assumes.  since is the
  path-mark from before they were worked out: a fact is assumed whatever
  path is taken, so one that rests on the path the evaluation is on (an
  alternative the path rules out was left out of it) is said of that path
  only."
  [st since fs]
  (let [path (:path @st)
        fs (if (or (empty? path) (= since (path-mark st)))
             fs
             (map (fn [f] [:=> (into [:and true] path) f]) fs))]
    (swap! st update :defs conj-all fs)))

(defn off-path
  "(f), run on no path in particular, for a value or a fact that is kept
  and read on others.  What it throws on is noted under this path; that a
  give-up in it is reachable is not known of this path."
  [st f]
  (let [{:keys [path throws]} @st]
    (if (empty? path)
      (f)
      (do
        (swap! st assoc :path [] :throws [])
        (try (f)
             (catch clojure.lang.ExceptionInfo e
               (throw (if (:writ.prove.symbolic/reachable (ex-data e))
                        (ex-info (ex-message e) (dissoc (ex-data e) :writ.prove.symbolic/reachable) e)
                        e)))
             (finally
               (swap! st (fn [s] (assoc s :path path
                                        :throws (conj-all throws (map #(reduce conj-f % path) (:throws s))))))))))))

(defn on-path
  "(f), with formula c added to the path the evaluation is on."
  [st c f]
  (swap! st update :path conj c)
  (try (f) (finally (swap! st update :path pop))))

(defn read-pol!
  "Read the current evaluation polarity (:pos, :neg, or :both), recording that
  evaluation consulted polarity so `run-once` only splits memo entries by polarity
  when a body actually depends on it."
  [st]
  (swap! st update :pol-reads (fnil inc 0))
  (:pol @st :both))

(defn with-pol
  "(f) with polarity p (:pos, :neg or :both) in st."
  [st p f]
  (let [old (:pol @st)]
    (swap! st assoc :pol p)
    (try (f) (finally (swap! st assoc :pol old)))))

(defn flip-pol [p]
  (case p :pos :neg :neg :pos :both))

(defn- relevant-defs
  "The definitions and facts formulas fs depend on: those of the variables
  they mention, and of the variables those definitions mention, and so on
  (constraint independence, as KLEE splits a query).  The rest constrain
  only variables fs never reach, so leaving them out cannot turn a
  satisfiable question unsatisfiable, and a refutation without them
  refutes with them."
  [st fs]
  (let [{:keys [defs def-of]} @st
        vars-of (fn [f] (filter symbol? (tree-seq coll? seq f)))
        cone (loop [todo (vec (mapcat vars-of fs)) seen #{}]
               (if-let [v (peek todo)]
                 (if (contains? seen v)
                   (recur (pop todo) seen)
                   (recur (into (pop todo) (some-> (get def-of v) vars-of)) (conj seen v)))
                 seen))]
    (filterv (fn [d] (some cone (vars-of d))) defs)))

(def ^:private max-prunes
  "The most branches one goal's evaluation asks the solver about."
  20)

(def ^:private max-prune-size
  "The most definitions and path conditions a branch is pruned under."
  400)

(defn- unreachable?
  "Is the path the evaluation is on impossible, under what the goal assumes
  -- its hypotheses, its variables' facts and the definitions so far?  Asked
  of the solver, with a small budget: :unsat, :sat or :unknown."
  [st]
  (let [{:keys [assumed path decls prunes]} @st
        defs (relevant-defs st (concat assumed path))]
    ;; a large formula is not asked about: the solver's budget bounds its
    ;; search, not the work of reading the formula in, and pruning only
    ;; ever buys completeness.  Nor are more than max-prunes questions
    ;; asked of one goal
    (swap! st update :prunes (fnil inc 0))
    (if (and (<= (+ (count assumed) (count defs) (count path)) max-prune-size)
             (< (or prunes 0) max-prunes))
      ;; only an :unsat prunes, and one without congruence is one with it
      (case (:result (try (solve/check (into [:and true] (concat assumed defs path)) decls {:budget 2000 :congruence false})
                          (catch clojure.lang.ExceptionInfo _ nil)))
        :unsat :unsat
        :sat :sat
        :unknown)
      :unknown)))

(defn pruned
  "(thunk), unless it gives up on a path no model reaches: that branch is
  never taken, so its value is :bottom and the evaluation goes on.  Only a
  give-up is pruned, and only on a path the solver refutes, so what is left
  is the code's meaning wherever it can run."
  [st thunk]
  (try (thunk)
       (catch clojure.lang.ExceptionInfo e
         (let [d (ex-data e)]
           (cond
             (or (not (:writ.prove.symbolic/outside d)) (:writ.prove.symbolic/spent d) (:writ.prove.symbolic/reachable d)) (throw e)
             :else
             (case (unreachable? st)
               :unsat (do (path-used! st) :bottom)
               ;; the paths of the pruned calls around this one are shorter,
               ;; so reachable too: none of them asks again
               :sat (throw (ex-info (ex-message e) (assoc d :writ.prove.symbolic/reachable true) e))
               (throw e)))))))

(defn guarded
  "(f x), or :bottom where Clojure would throw, noting that it does."
  [st f x]
  (try (f x)
       (catch clojure.lang.ExceptionInfo e
         (if (:writ.prove.symbolic/throws (ex-data e))
           (do (record-throw! st true) :bottom)
           (throw e)))))

(defn lazily
  "(f), the lazy seq a call of map, filter and the like gives: such a call
  throws only once the seq is walked, so where walking it would throw what
  it gives is not known here."
  [f]
  (try (f)
       (catch clojure.lang.ExceptionInfo e
         (if (:writ.prove.symbolic/throws (ex-data e))
           (give-up! "a lazy seq that throws when it is walked")
           (throw e)))))

(defn expand-atoms
  "Expand formulas in `init` into `atoms` by flattening :and (including through
  :def-of). Optional `on-node` fn `[def-of out p]` returns extra formulas to
  enqueue for nodes that are not plain :and."
  ([def-of atoms init] (expand-atoms def-of atoms init nil))
  ([def-of atoms init on-node]
   (loop [todo (vec init) out atoms]
     (if-let [p (peek todo)]
       (let [todo (pop todo)]
         (cond
           (or (true? p) (contains? out p)) (recur todo out)
           (and (vector? p) (= :and (first p))) (recur (into todo (rest p)) (conj out p))
           (and (symbol? p) (let [d (get def-of p)] (and (vector? d) (= :and (first d)))))
           (recur (into todo (rest (get def-of p))) (conj out p))
           :else (let [extra (when on-node (on-node def-of out p))]
                   (recur (if (seq extra) (into todo extra) todo) (conj out p)))))
       out))))

(defn- path-atoms
  "Positive and negative atoms implied syntactically by path (flattening :and,
  including through :def-of). Cached per identical path vector on st."
  [st path]
  (if (empty? path)
    #{}
    (let [s @st]
      (if (identical? path (:path-atoms-path s))
        (:path-atoms s)
        (let [out (expand-atoms (:def-of s) #{} path)]
          (swap! st assoc :path-atoms-path path :path-atoms out)
          out)))))

(defn path-contradicts?
  "Is guard g syntactically contradicted by path atoms?"
  [atoms g]
  (cond
    (false? g) true
    (empty? atoms) false
    (and (vector? g) (= :and (first g))) (boolean (some #(path-contradicts? atoms %) (rest g)))
    (and (vector? g) (= :not (first g))) (contains? atoms (second g))
    :else (contains? atoms [:not g])))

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
    {:vec (mapv #(fresh-like st %) (:vec v))})))

(defn flat
  "The solver terms of an element, part by part, or nil when it has a
  part no predicate can take."
  [v]
  (cond (contains? v :int) [(:int v)]
        (contains? v :const) [(:const v)]
        (:vec v) (let [ps (map flat (:vec v))] (when (every? some? ps) (vec (apply concat ps))))
        :else nil))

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

;; --- maps of any size -------------------------------------------------------------
;;
;; A map of unknown size -- a variable of type (Map K V) or (Index :k R) -- is
;; McCarthy's array read as uninterpreted fns, as SMT solvers reduce the
;; theory of arrays: its base says, for each key, whether the key is in it
;; (a predicate of the key) and what it holds there (a value of type V whose
;; every scalar part is an uninterpreted fn of the key).  What the code does
;; to it is a chain of stores on the base, newest last: [g k p v], when
;; formula g holds, key k is in the map exactly when p holds, and holds v.
;; A lookup reads the chain from its newest store down to the base, so a
;; read over a write is an if on whether the keys are equal; two maps over
;; one base are equal when they agree at every key either chain stores, since
;; everywhere else both read the base (extensionality).  All of it is
;; integer arithmetic and uninterpreted fns, the solver's own theory, so its
;; certificates are checked as any others.

(defn uf!
  "The uninterpreted fn (kind :fn) or predicate (:pred) of n integer
  arguments standing for the part at path of the values of map base b: one
  symbol per base and path."
  [st b path kind n]
  (let [k [(:id b) path kind]]
    (or (get-in @st [:ufs k])
        (let [f (fresh! st kind)]
          (swap! st #(-> % (assoc-in [:ufs k] f) (assoc-in [:decls f] [kind n])))
          f))))

(defn plain-type [ty]
  (cond (symbol? ty) (symbol (name ty))
        (seq? ty) (apply list (map #(if (symbol? %) (symbol (name %)) %) ty))
        :else ty))

(defn- uf-at
  "The uninterpreted fn (kind :fn) or predicate (:pred) of map base b at
  part path, applied to integer terms args."
  [st b path kind args]
  (into [(if (= :pred kind) :papp :app) (uf! st b path kind (count args))] args))

(defn- seq-template
  "template, for a type that is a list: (Tuple ...), (Opt T), (Vec T),
  (List T), (Map K V) or (Index :k R)."
  [st b path ty args]
  (cond
    (and (seq? ty) (= 'Tuple (first ty)))
    {:vec (vec (map-indexed (fn [i t] (template st b (conj path i) t args)) (rest ty))) :kind :vector}
    (and (seq? ty) (= 'Opt (first ty)) (= 2 (count ty)))
    (let [here (uf-at st b (conj path :some) :pred args)]
      (union-of st [[[:not here] {:nil true}] [here (template st b (conj path :val) (second ty) args)]]))
    (and (seq? ty) (= 'Vec (first ty)))
    (seqv-of st {:id [(:id b) path] :args args} (second ty) :vector)
    (and (seq? ty) (= 'List (first ty))) (do (give-up-on-nan! (second ty)) {:opaque (uf-at st b path :fn args)})
    (and (seq? ty) (or (= 'Map (first ty)) (kind/index-type? ty)))
    (amap-of st {:id [(:id b) path] :args args} ty)
    :else (give-up! (str "a map of unknown size holding values of type " (pr-str ty)))))

(defn record-type?
  "Is ty a record type, a map of its keys to their types?  A key is a
  keyword, or another literal: {\"c1\" Int \"c2\" Int} is a record of two
  string keys, and {1 String} one of an integer key, read as the keys a
  writ type names (writ.spec.prop's conformer).  {} names none."
  [ty]
  (and (map? ty) (every? #(or (keyword? %) (kind/literal-type? %)) (keys ty))))

(defn- call-base?
  "Is base id the value of a call, or a part of one?  Each call returns
  an object of its own: two calls of one fn on one argument are equal
  values, but not one object."
  [id]
  (and (vector? id) (or (= :call (first id)) (call-base? (first id)))))

(defn- record-template
  "template, for a record type ty."
  [st b path ty args]
  (identified
   {:map (vec (for [[k kt] (sort-by (comp str key) ty)
                    :let [opt? (and (seq? kt) (= 'Opt (first (plain-type kt))))]]
                [(if opt? (uf-at st b (conj path k :in) :pred args) true)
                 (lit-value st k)
                 (template st b (conj path k) kt args)]))
    ;; the keys its record does not name, the same at the same key
    :rest (uf-at st b (conj path :rest) :fn args)}
   ;; the object a variable's map or vector holds there
   (not (or (:no-ident @st) (call-base? (:id b))))))

(defn template
  "The value of type ty that map base b holds at the key whose integer
  terms are args, at part path of the base's values: each scalar part an
  uninterpreted fn of args, and the facts its type gives -- a Nat at least
  0 -- among the definitions, which the formula assumes."
  [st b path ty args]
  (let [ty (plain-type ty)]
    (cond
      (= 'Int ty) {:int (uf-at st b path :fn args)}
      (= 'Nat ty) (let [x (uf-at st b path :fn args)] (swap! st update :defs conj [:<= 0 x]) {:int x})
      (= 'Bool ty) {:bool (uf-at st b path :pred args)}
      (contains? '#{Keyword String Char Symbol} ty)
      {:const (uf-at st b path :fn args) :ctype ('{Keyword :keyword String :string Char :char Symbol :symbol} ty)}
      ;; a choice of literals of one kind: one of them, as a variable of it is
      (and (seq? ty) (= 'Or (first ty)) (next ty) (some (fn [p] (every? p (rest ty))) [integer? keyword? string?]))
      (let [x (uf-at st b path :fn args) ls (rest ty)]
        (swap! st update :defs conj (into [:or] (for [l ls] [:= x (if (integer? l) l (code! st l))])))
        (if (integer? (first ls)) {:int x} {:const x :ctype (ctype-of (first ls))}))
      (and (record-type? ty) (seq ty))
      (record-template st b path ty args)
      :else (seq-template st b path ty args))))

(defn- record-field-type [r k]
  (let [r (plain-type r)] (when (map? r) (get r k))))

(defn- amap-of
  "A map of unknown size of type ty, (Map K V) or (Index :k R), over base b."
  [_ b ty]
  (let [ty (plain-type ty)]
    (if (kind/index-type? ty)
      (let [{k :key r :of} (kind/index-parts ty)
            kt (or (record-field-type r k)
                   (give-up! (str "an index of records that do not name its key " k)))]
        {:amap {:base b :stores [] :kt kt :vt r :index k}})
      (do (give-up-on-nan! (nth ty 1) (nth ty 2))
          {:amap {:base b :stores [] :kt (nth ty 1) :vt (nth ty 2)}}))))

(defn key-terms
  "The integer terms of value x as a key of type kt, or nil when x is no
  value of kt, and so is in no map of keys of kt."
  [st x kt]
  (let [kt (plain-type kt)]
    (cond
      (contains? '#{Int Nat} kt) (when (contains? x :int) [(:int x)])
      (contains? '#{Keyword String Char Symbol} kt)
      (when (and (contains? x :const)
                 (or (nil? (:ctype x))
                     (= (:ctype x) ('{Keyword :keyword String :string Char :char Symbol :symbol} kt))))
        [(:const x)])
      (and (seq? kt) (= 'Tuple (first kt)))
      (when (and (:vec x) (= (count (:vec x)) (count (rest kt))))
        (let [ps (map #(key-terms st %1 %2) (:vec x) (rest kt))]
          (when (every? some? ps) (vec (apply concat ps)))))
      :else (give-up! (str "a map of unknown size keyed by " (pr-str kt))))))

(def max-gen
  "How deep instances nest: a quantified test met while instantiating
  another is one generation deeper, and only the first two are
  instantiated -- the matching depth an SMT solver bounds, so instances
  that make keys that make instances end."
  1)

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

;; --- sequences ------------------------------------------------------------------
;;
;; A vector of unknown length -- a variable of type (Vec T), or one a map of
;; unknown size holds -- is an array too: a base, whose length is an
;; uninterpreted fn of the base's arguments and whose element at index i is
;; a value of type T built of uninterpreted fns of the arguments and i.  A
;; value is a slice of the base, [off, off+len), and the known elements the
;; code conj'd after it: first and rest move the slice, conj adds after it,
;; count is the slice's length and the known elements', and some, every?,
;; filter and the like quantify over the slice's indices as a map's over
;; its keys.

(defn seq-len
  "The length of sequence base b, never negative."
  [st b]
  (let [k [(:id b) (:args b) :len]]
    (or (get-in @st [:base-reads k])
        (let [args (vec (:args b))
              l (into [:app (uf! st b [:len] :fn (count args))] args)]
          (swap! st #(-> % (update :defs conj [:<= 0 l]) (assoc-in [:base-reads k] l)))
          l))))

(defn loose-type
  "Type ty without what it says of a value beyond its shape: a Nat an Int,
  a choice of literals of one kind any of that kind, an index a map."
  [ty]
  (let [ty (plain-type ty)]
    (cond
      (= 'Nat ty) 'Int
      (record-type? ty) (into {} (map (fn [[k t]] [k (loose-type t)])) ty)
      (not (seq? ty)) ty
      (kind/index-type? ty) (let [{k :key r :of} (kind/index-parts ty)]
                              (list 'Map (loose-type (record-field-type r k)) (loose-type r)))
      (= 'Or (first ty)) (cond (not (next ty)) ty
                               (every? integer? (rest ty)) 'Int
                               (every? keyword? (rest ty)) 'Keyword
                               (every? string? (rest ty)) 'String
                               :else ty)
      ;; a map keyed by literals is read by them
      (and (= 'Map (first ty)) (= 3 (count ty)) (not= 'Nat (plain-type (second ty))))
      (list 'Map (second ty) (loose-type (nth ty 2)))
      :else (apply list (first ty) (map loose-type (rest ty))))))

(declare of-shape?)

(defn- record-of-shape?
  "of-shape?, of a record type."
  [st v ty]
  (and (:map v)
       (every? (fn [[_ k _]] (integer? (or (:const k) (:int k)))) (:map v))
       (every? (fn [[k kt]]
                 (let [opt? (and (seq? kt) (= 'Opt (first kt)))
                       here (filter (fn [[p k2 _]] (and (not (false? p)) (= k2 (lit-value st k)))) (:map v))]
                   (and (or opt? (some (comp true? first) here))
                        (every? (fn [[_ _ x]] (of-shape? st x kt)) here))))
               ty)))

(defn of-shape?
  "Is every value v may be one a template of loose-type ty can stand for?
  An element read of a base is of its type, so a base must not be said to
  hold a value that is not."
  [st v ty]
  (let [all? (fn [xs t] (every? #(of-shape? st % t) xs))
        head (when (seq? ty) (first ty))]
    (cond
      (= :bottom v) true
      (:union v) (all? (map second (:union v)) ty)
      (= 'Int ty) (contains? v :int)
      (= 'Bool ty) (contains? v :bool)
      ;; reading an element of type Any gives up
      (= 'Any ty) true
      (contains? '#{Keyword String Char Symbol} ty)
      (= (:ctype v) ('{Keyword :keyword String :string Char :char Symbol :symbol} ty))
      (record-type? ty) (record-of-shape? st v ty)
      (= 'Opt head) (or (:nil v) (of-shape? st v (second ty)))
      (= 'Tuple head) (and (:vec v) (= :vector (:kind v)) (= (count (:vec v)) (count (rest ty)))
                           (every? true? (map #(boolean (of-shape? st %1 %2)) (:vec v) (rest ty))))
      (= 'Vec head) (or (and (:vec v) (= :vector (:kind v)) (all? (:vec v) (second ty)))
                        (and (:seqv v) (= :vector (:kind (:seqv v)))
                             (= (second ty) (loose-type (:et (:seqv v))))
                             (all? (:sfx (:seqv v)) (second ty))))
      (= 'Map head) (let [{:keys [kt vt index stores]} (:amap v)]
                      (and (:amap v)
                           (= ty (if index (list 'Map (loose-type kt) (loose-type vt)) (loose-type (list 'Map kt vt))))
                           (all? (map second stores) (second ty))
                           (all? (map #(nth % 3) (remove (comp false? #(nth % 2)) stores)) (nth ty 2))))
      (= 'List head) (contains? v :opaque)
      ;; a type no template reads: an element of it is never looked at
      :else (symbol? ty))))

(defn- seqv-of
  "A vector of unknown length of elements of type et over base b, whole."
  [st b et kind]
  (give-up-on-nan! et)
  {:seqv {:base b :off 0 :len (seq-len st b) :sfx [] :kind kind :et et}})

(defn seq-elem
  "The element of sequence s's base at index term j."
  [st s j]
  (let [{:keys [base et]} (:seqv s)
        k [(:id base) (:args base) [:el j]]]
    (or (get-in @st [:base-reads k])
        (let [v (template st base [:el] et (conj (vec (:args base)) j))]
          (swap! st #(-> % (assoc-in [:base-reads k] v)
                         (cond-> (<= (:gen % 0) max-gen)
                           (-> (update-in [:ground (:id base) (:args base)] (fnil conj []) {:int j})
                               (update-in [:ground ::index []] (fnil conj []) {:int j})))))
          v))))

(defn seq-slice-has
  "The formula for 'index x of s's base is in its slice'."
  [s x]
  (let [{:keys [off len]} (:seqv s)]
    (if (contains? x :int)
      [:and [:<= off (:int x)] [:< (:int x) [:+ off len]]]
      false)))

(defn seq-count [s]
  (let [{:keys [len sfx]} (:seqv s)] (fold [:+ len (count sfx)])))

(defn within!
  "A variable for '0 <= i < n', the same one each time it is asked of the
  same i and n, so a value read on its path is known to be in range."
  [st i n]
  (let [k [:within (fold i) (fold n)]]
    (or (get-in @st [:term-names k])
        (let [v (define! st :bool [:and [:<= 0 i] [:< i n]])]
          (swap! st assoc-in [:term-names k] v)
          v))))

(defn seq-nth
  "[in-range value]: s's element at index term i, counting from its start."
  [st s i]
  (let [{:keys [off len sfx]} (:seqv s)
        in-base (within! st i len)
        from-sfx (reduce (fn [acc k]
                           (merge-values st (define! st :bool [:= i [:+ len k]]) (nth sfx k) acc))
                         :bottom (reverse (range (count sfx))))
        v (merge-values st in-base (seq-elem st s (fold [:+ off i])) from-sfx)]
    [(within! st i (seq-count s)) v]))

(defn seq-first [st s]
  (let [[in v] (seq-nth st s 0)] (merge-values st in v {:nil true})))

(defn- term-name!
  "A variable for integer term e, the same one each time e is named: a
  term that names another twice, named, stays small when it is built on."
  [st e]
  (let [e (fold e)]
    (if (or (symbol? e) (integer? e))
      e
      (or (get-in @st [:term-names e])
          (let [v (define! st :int e)]
            (swap! st assoc-in [:term-names e] v)
            v)))))

(defn seq-rest
  "s without its first element, a seq."
  [st s]
  (let [{:keys [off len sfx]} (:seqv s)
        ;; the test itself, not a name for it, so the rest of one slice is
        ;; the same term however often it is taken
        some? [:> len 0]]
    (if (empty? sfx)
      ;; the length is named: it reads len twice, and a rest of the rest
      ;; would read that twice again
      {:seqv (assoc (:seqv s) :off (term-name! st [:+ off [:ite some? 1 0]])
                    :len (term-name! st [:ite some? [:- len 1] 0]) :kind :seq)}
      (union-of st [[some? {:seqv (assoc (:seqv s) :off (fold [:+ off 1]) :len (fold [:- len 1]) :kind :seq)}]
                    [[:not some?] {:seqv (assoc (:seqv s) :len 0 :sfx (vec (rest sfx)) :kind :seq)}]]))))

(defn seq-last [st s]
  (let [{:keys [off len sfx]} (:seqv s)]
    (if (seq sfx)
      (peek sfx)
      (merge-values st (define! st :bool [:> len 0]) (seq-elem st s (fold [:- [:+ off len] 1])) {:nil true}))))

(defn seq-append
  "s with the known elements xs after it. Appending elements may introduce
  duplicates, so any :distinct mark on the sequence is cleared."
  [s xs]
  (if (seq xs)
    (update s :seqv #(-> % (update :sfx into xs) (dissoc :distinct)))
    s))

;; --- walking every entry of a map of unknown size ------------------------------

;;
;; (every? f (vals m)), (some f (keys m)), (filter f (vals m)) and the like
;; quantify over the keys m holds.  The vals, keys or entries of m are a view
;; of it, a pipeline of filters and maps applied to the entry at each key;
;; a quantified test over a view is a boolean b with two sides, as an SMT
;; solver reads a quantifier:
;;
;;   - b true: the test holds at each key the formula reads the map at --
;;     the keys a lookup, a store or another quantifier's witness names --
;;     instantiated there once the goal is read (the array property fragment
;;     of Bradley, Manna and Sipma, where these instances decide it)
;;   - b false: it fails at a key w, a fresh one, the witness
;;
;; Both sides hold of b taken as the test's truth, with w its failing key
;; when there is one, so a formula valid with them is valid of the code.

(defn view-of
  "A view of the elements of src, a map of unknown size or a vector of
  unknown length: a map's :vals, :keys or :entries, a vector's elements."
  [src proj]
  {:view {:src src :proj proj :steps []}})

(defn view-step [v step]
  (-> v (update-in [:view :steps] conj step) (update :view dissoc :kind)))

(defn as-view
  "x as a view: a map of unknown size as its entries, a vector of unknown
  length as its elements, a view as itself."
  [x]
  (cond (:view x) x
        (:amap x) (view-of x :entries)
        (:seqv x) (view-of x :vals)
        :else nil))

(def index-base
  "The base a range's keys are read at: every index any vector of unknown length is
  read at, every key a range's quantifier is instantiated or fails at, and every
  integer its body compares that key with (Bradley, Manna and Sipma's index set)."
  {:id ::index :args []})

(defn range-view
  "The integers from term l up to term h, as a view: (every? f (range l h)) and (some f
  (range l h)) quantify over them as over a vector's indices."
  [l h]
  {:view {:src {:range [l h]} :proj :vals :steps []}})

(defn note-index!
  "Integer term t, read as an index: a key of index-base, where a range's quantified
  facts are instantiated."
  [st t]
  (swap! st (fn [s] (cond-> s
                      (<= (:gen s 0) max-gen)
                      (update-in [:ground (:id index-base) (:args index-base)] (fnil conj []) {:int t})))))

(defn note-compare!
  "Integer terms a and b compared: when one is a range quantifier's key, the other is an
  index its facts are instantiated at, as an index guard's term is."
  [st a b]
  (let [ks (:range-keys @st)]
    (when (seq ks)
      (cond (contains? ks a) (note-index! st b)
            (contains? ks b) (note-index! st a)))))

(defn view-base
  "The base a view's keys are keys of, and their type."
  [v]
  (let [src (:src (:view v))]
    (cond (:amap src) [(:base (:amap src)) (:kt (:amap src))]
          (:range src) [index-base 'Int]
          :else [(:base (:seqv src)) 'Int])))

(defn witness-key
  "A fresh key of type kt."
  [st kt]
  (let [facts (atom [])
        w (var-value st facts kt (:tenv @st) 'witness)]
    (swap! st update :defs conj-all @facts)
    w))

(defn one [c] [:ite c 1 0])

(defn contribution
  "What element e, there when c holds, adds to an aggregate: 1 to a count,
  its value to a sum.  An e that is no integer does not make the sum throw:
  it may not be there, and (apply + [nil]) is nil on Jolt."
  [kind c e]
  (cond (= :count kind) (one c)
        (false? c) 0
        (= :bottom e) (give-up! "a sum of elements that throw")
        (contains? e :int) [:ite c (:int e) 0]
        :else (give-up! "a sum of values not known to be integers")))

(defn plus? [f]
  (and (:named f) (= '+ (some-> (second (:named f)) name symbol))))

;; --- variables ------------------------------------------------------------------

(defn- any-var-value
  "A variable of type Any: an integer, a constant, a boolean, nil, or
  something else, opaque -- every value is one of these, so a formula
  valid over the five holds of every value.  A constant is one of the four
  kinds, each its own alternative, so a symbol? or keyword? of it is
  decided with the kind."
  [st facts]
  (let [tag (fresh! st :int)]
    (swap! facts conj [:<= 0 tag 7])
    (union-of st [[[:= tag 0] {:int (fresh! st :int)}]
                  [[:= tag 1] {:const (fresh! st :int) :ctype :keyword}]
                  [[:= tag 2] {:const (fresh! st :int) :ctype :symbol}]
                  [[:= tag 3] {:const (fresh! st :int) :ctype :string}]
                  [[:= tag 4] {:const (fresh! st :int) :ctype :char}]
                  [[:= tag 5] {:bool (fresh! st :bool)}]
                  [[:= tag 6] {:nil true}]
                  [[:= tag 7] {:opaque (fresh! st :int)}]])))

(defn- record-var-value
  "A variable of record type ty: an entry per key, an (Opt T) key's there
  only when its flag says so; and keys the record does not name, unknown."
  [st facts ty tenv v]
  (identified
   {:map (vec (for [[k kt] (sort-by (comp str key) ty)
                    :let [opt? (and (seq? kt) (= 'Opt (first kt)))]]
                [(if opt? (fresh! st :bool) true)
                 (lit-value st k)
                 (var-value st facts kt tenv v)]))
    :rest (fresh! st :int)
    ;; true when it holds no key it does not name: a walk of every entry
    ;; is exact under it (walk!)
    :none (fresh! st :bool)}
   ;; the variable's own object
   (not (:no-ident @st))))

(defn- finite-literals
  "The values of a type that has finitely many, each a literal: Bool, a
  literal, or a choice of literals; nil for any other type."
  [ty]
  (cond (= 'Bool ty) [true false]
        (kind/literal-type? ty) [ty]
        (and (seq? ty) (= 'Or (first ty)) (next ty) (every? kind/literal-type? (rest ty))) (vec (distinct (rest ty)))
        :else nil))

(defn each-alt
  "Set membership test mem, of a value of one shape, for any value: of one
  of several alternatives, whether the one it is is in the set."
  [mem]
  (fn [x]
    (cond (= :bottom x) false
          (:union x) (into [:or false] (for [[g v] (:union x)] (conj-f g (mem v))))
          :else (mem x))))

(defn like?
  "May value x, of parts a predicate can take (flat), be = to one shaped
  like tmpl: a number is no keyword, nor is [1] 1, whatever terms they
  have."
  [tmpl x]
  (cond (contains? tmpl :int) (contains? x :int)
        (contains? tmpl :const) (and (contains? x :const)
                                     (if (and (:ctype tmpl) (:ctype x))
                                       (= (:ctype tmpl) (:ctype x))
                                       (give-up! "a constant of a kind not known, in a set")))
        (:vec tmpl) (and (some? (:vec x)) (= (count (:vec tmpl)) (count (:vec x)))
                         (every? true? (map like? (:vec tmpl) (:vec x))))
        :else false))

(defn- literal-equal
  "The formula for (= x l), l the value of a literal, x a value of any shape."
  [x l]
  (cond (opaque? x) (give-up! "comparing a value of type Any with a set's literal")
        (contains? l :const) (if (and (contains? x :const) (or (nil? (:ctype x)) (= (:ctype x) (:ctype l))))
                               [:= (:const x) (:const l)]
                               false)
        (contains? l :int) (if (contains? x :int) [:= (:int x) (:int l)] false)
        (contains? l :bool) (if (contains? x :bool) [:iff (:bool x) (:bool l)] false)
        (:nil l) (boolean (:nil x))
        :else (give-up! "a set's literal")))

(defn- literal-set-var-value
  "A variable of type (Set T), T a type of finitely many literals: each of
  them in it or not, a Boolean apiece, so a set of them is exactly the
  values it may hold, and its count, its members and what it is after a
  conj or a disj are all known."
  [st ls]
  (let [es (mapv (fn [l] [(fresh! st :bool) (lit-value st l)]) ls)]
    {:set {:mem (each-alt (fn [x] (into [:or false] (for [[g l] es] (conj-f g (literal-equal x l))))))
           :elems es
           ;; the variable's own object, which iterates in one order each
           ;; time it is walked (obj)
           :obj [(symbol (str "%obj" (:n (swap! st update :n inc)))) es]
           :distinct true
           :clj-set true
           :elem (second (first es))}}))

(defn- set-var-value*
  "A variable of type (Set T): a predicate the solver knows nothing about."
  [st ty tenv v]
  (let [tmpl (var-value st (atom []) (second ty) tenv v)
        n (count (or (flat tmpl) (give-up! (str "a set of " (pr-str (second ty))))))
        p (fresh! st :pred)]
    (swap! st assoc-in [:decls p] [:pred n])
    {:set {:pred p
           :clj-set true
           :mem (each-alt (fn [x] (if (and (flat x) (like? tmpl x)) (into [:papp p] (flat x)) false)))
           :elem tmpl}}))

(defn- set-var-value
  "A variable of type (Set T): a predicate the solver knows nothing about,
  or, of finitely many literals, which of them it holds."
  [st ty tenv v]
  (if-let [ls (finite-literals (second ty))]
    (literal-set-var-value st ls)
    (set-var-value* st ty tenv v)))

(defn- data-var-value
  "A variable of data type ty, one with no parameters: one of its
  constructors, the solver choosing which."
  [st facts ty tenv v]
  (let [ctors (sort-by str (keys (get-in tenv [ty :ctors])))
        tag (fresh! st :int)]
    (when (some (fn [c] (some #(= ty (if (symbol? %) (symbol (name %)) %))
                              (get-in tenv [ty :ctors c :fields])))
                ctors)
      (give-up! (str "the recursive data type " ty)))
    (swap! facts conj [:<= 0 tag (dec (count ctors))])
    (union-of st (map-indexed
                   (fn [i c]
                     [[:= tag i]
                      {:vec (into [{:const (code! st (keyword (str c))) :ctype :keyword}]
                                  (map #(var-value st facts % tenv v)
                                       (get-in tenv [ty :ctors c :fields])))
                       :kind :vector}])
                   ctors))))

(defn- literal-choice
  "A variable of type (Or l ...), its ls literals of one kind, integers,
  keywords or strings: one fresh variable, and the fact that it is one of
  them."
  [st facts ls]
  (let [x (fresh! st :int)]
    (swap! facts conj (into [:or] (for [l ls] [:= x (if (integer? l) l (code! st l))])))
    (if (integer? (first ls)) {:int x} {:const x :ctype (ctype-of (first ls))})))

(defn- or-var-value
  "A variable of type (Or A ...): a literal choice when its parts are
  literals of one kind, else one of its parts, the solver choosing which.
  A part symbolic evaluation cannot hold makes it a value of type Any,
  which takes in every value of the parts."
  [st facts ty tenv v]
  (let [as (rest ty)]
    (if (some (fn [p] (every? p as)) [integer? keyword? string?])
      (literal-choice st facts as)
      (let [gs (mapv (fn [_] (fresh! st :bool)) (butlast as))
            guard (fn [i] (conj-f (get gs i true) (reduce conj-f true (map (fn [g] [:not g]) (take i gs)))))
            parts (try (vec (map-indexed (fn [i a] [(guard i) (if (kind/literal-type? a) (lit-value st a) (var-value st facts a tenv v))])
                                         as))
                       (catch clojure.lang.ExceptionInfo e
                         (if (:writ.prove.symbolic/outside (ex-data e)) nil (throw e))))]
        (if parts
          (union-of st parts)
          (any-var-value st facts))))))

(defn- headed-var-value
  "var-value, for a type `(Head ...)`: a tuple, a choice or an optional, or
  nil when the head is none of those."
  [st facts ty tenv v]
  (case (first ty)
    ;; writ draws a tuple as a vector, and its shape test asks for one
    Tuple {:vec (mapv #(var-value st facts % tenv v) (rest ty)) :kind :vector}
    Or (when (next ty) (or-var-value st facts ty tenv v))
    ;; a T or nil
    Opt (when (= 2 (count ty))
          (let [c (fresh! st :bool)]
            (union-of st [[c {:nil true}] [[:not c] (var-value st facts (second ty) tenv v)]])))
    nil))

(defn- other-var-value
  "var-value, for a vector, list, map or set type, or a data type."
  [st facts ty tenv v]
  (cond
    ;; a vector of unknown length: opaque, but known to be a vector, so
    ;; (vector? v) is true of it and a law that only passes it along is
    ;; decided without its elements; reading them gives up, as for Any
    (and (seq? ty) (= 'Vec (first ty)))
    (seqv-of st {:id (symbol (str "%vec" (:n (swap! st update :n inc)))) :args []} (second ty) :vector)
    ;; any seq, nil among them: opaque, so a law that only passes it
    ;; along, or a record that holds one, is decided without it; reading
    ;; it gives up
    (and (seq? ty) (= 'List (first ty)))
    (do (give-up-on-nan! (second ty)) {:opaque (fresh! st :int)})
    ;; a map whose keys are of finitely many literals: each of them there or
    ;; not, a Boolean apiece, with a value of its type; no other key
    (and (seq? ty) (= 'Map (first ty)) (= 3 (count ty)) (finite-literals (second ty)))
    {:map (vec (for [k (finite-literals (second ty))]
                 [(fresh! st :bool) (lit-value st k) (var-value st facts (nth ty 2) tenv v)]))}
    ;; a map of unknown size: a base of its own
    (and (seq? ty) (or (and (= 'Map (first ty)) (= 3 (count ty))) (kind/index-type? ty)))
    (amap-of st {:id (symbol (str "%map" (:n (swap! st update :n inc)))) :args []} ty)
    (and (seq? ty) (= 'Set (first ty)))
    (set-var-value st ty tenv v)
    (and (symbol? ty) (get-in tenv [ty :ctors]) (empty? (:params (get tenv ty))))
    (data-var-value st facts ty tenv v)
    :else (give-up! (str "a variable `" v "` of type " (pr-str ty)))))

(defn- coll-var-value
  "var-value, for a type that is a list, a choice, or a data type."
  [st facts ty tenv v]
  (or (when (seq? ty) (headed-var-value st facts ty tenv v))
      (other-var-value st facts ty tenv v)))

(defn var-value
  "The value of a variable of type ty: fresh solver variables, and the
  facts its type gives, such as a Nat at least 0."
  [st facts ty tenv v]
  (let [ty (if (seq? ty) (apply list (map #(if (symbol? %) (symbol (name %)) %) ty))
               (if (symbol? ty) (symbol (name ty)) ty))]
    (cond
      (= 'Int ty) {:int (fresh! st :int)}
      (= 'Nat ty) (let [x (fresh! st :int)]
                    (swap! facts conj [:<= 0 x])
                    (swap! st assoc-in [:bounds x] [0 nil])
                    {:int x})
      (= 'Bool ty) {:bool (fresh! st :bool)}
      (contains? '#{Keyword String Char Symbol} ty)
      {:const (fresh! st :int) :ctype ('{Keyword :keyword String :string Char :char Symbol :symbol} ty)}
      (= 'Any ty) (any-var-value st facts)
      ;; a literal type holds its one value
      (kind/literal-type? ty) (lit-value st ty)
      ;; a record; {} names no key, so it is any map
      (record-type? ty)
      (record-var-value st facts ty tenv v)
      :else (coll-var-value st facts ty tenv v))))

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
  that only adds models, so a formula valid over them holds."
  [st op vs f]
  (if (some opaque? vs) (unknown! st op vs :bool) (decided (f))))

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

(defn fold
  "An integer term with its literal parts computed: [:+ 1 2] is 3, and [:+ 0 x] is x, so
  that one index read twice is one key."
  [t]
  (step!)
  (if (vector? t)
    (let [[op & xs] t
          xs (map #(if (keyword? %) % (fold %)) xs)]
      (cond
        (and (contains? #{:+ :- :* :neg :quot :mod :abs :max :min} op) (every? integer? xs))
        (case op
          :+ (apply + xs) :- (apply - xs) :* (apply * xs) :neg (- (first xs))
          :quot (quot (first xs) (second xs)) :mod (mod (first xs) (second xs))
          :abs (abs (first xs)) :max (apply max xs) :min (apply min xs))
        (and (= :+ op) (= 1 (count (remove #{0} xs)))) (first (remove #{0} xs))
        :else (into [op] xs)))
    t))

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
         (:vec v) (let [xs (mapv walk (:vec v))]
                    (cond (some #{:writ.prove.symbolic/none} xs) :writ.prove.symbolic/none
                          (= :vector (:kind v)) xs
                          (= :seq (:kind v)) (apply list xs)
                          :else :writ.prove.symbolic/none))
         ;; a set, or a filtered seq in its order; a seq whose order is not
         ;; known is no one value
         (and (:set v) (:elems (:set v)) (or (:clj-set (:set v)) (:ordered (:set v)))
              (every? (comp true? first) (:elems (:set v))))
         (let [{:keys [elems clj-set kind]} (:set v)
               xs (mapv (comp walk second) elems)]
           (cond (some #{:writ.prove.symbolic/none} xs) :writ.prove.symbolic/none
                 clj-set (set xs)
                 (= :vector kind) xs
                 :else (apply list xs)))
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

(defn- any-value
  "A value the solver may choose freely, of any shape: what a lookup into a
  value of unknown shape returns."
  [st]
  (let [facts (atom [])
        v (var-value st facts 'Any {} 'lookup)]
    ;; its type's facts join the definitions, which the formula assumes
    (swap! st update :defs conj-all @facts)
    v))

(defn- chars?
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

(declare unknown-value)

(defn opaque-first
  "The first of opaque v: some value, or a char or nil of a string's."
  [st v]
  (if (chars? v)
    (let [none (define! st :bool [:= (opaque-count st v) 0])]
      (union-of st [[none {:nil true}]
                    [[:not none] {:const (unknown! st 'first v :int) :ctype :char}]]))
    (unknown-value st 'first v)))

(defn opaque-seq
  "The seq of opaque v where it has elements."
  [st v]
  (cond-> {:opaque (unknown! st 'seq v :int)} (chars? v) (assoc :seq true :chars true)))

(defn unknown-value
  "What op returns of an opaque v: some value, the same each time op is
  asked of v (Ackermann again)."
  [st op v]
  (let [k [op v]]
    (or (get-in @st [:unknown-values k])
        (let [x (any-value st)] (swap! st assoc-in [:unknown-values k] x) x))))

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
