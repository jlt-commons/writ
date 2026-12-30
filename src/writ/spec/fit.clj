(ns writ.spec.fit
  "Generators fitted to the code: the literals and keyword fields it
  compares with, refinement generators, and the type environment a check
  draws from."
  (:require [clojure.walk :as walk]
            [writ.arity :as arity]
            [writ.multi :as multi]
            [writ.book :as book]
            [writ.kind :as kind]
            [writ.lower :as l]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.random :as random]
            [clojure.test.check.rose-tree :as rose]
            [writ.prove.translate]
            [writ.spec.surface :refer [fail! one-line-helpers registry source-url]]
            [writ.spec.prop :refer [conforms? data-decl head? plain refinement]]
            [writ.spec.gen :refer [index-records type->gen]]
            [writ.spec.static :refer [core-name? ns-names]]
            [writ.spec.plan :refer [tenv-of]]
            [writ.source :as source]))

(def ^:private int-window 2000)

(defn- literals
  "The scalars a form mentions: its literals, the values of the constants
  it names, and the same for the spec's own fns it calls, so a generator
  can favour the values a predicate singles out."
  [form spec-ns bodies]
  (loop [todo (conj clojure.lang.PersistentQueue/EMPTY form), seen #{}, out #{}]
    (if-let [f (peek todo)]
      (let [xs (tree-seq coll? seq f)
            called (for [x xs :when (and (symbol? x) (contains? bodies (symbol (name x)))
                                         (not (contains? seen (symbol (name x)))))]
                     (symbol (name x)))
            consts (for [x xs :when (symbol? x)
                         :let [v (try (ns-resolve (the-ns spec-ns) x) (catch Throwable _ nil))]
                         :when (and (var? v) (bound? v))
                         :let [c @v]
                         :when (or (number? c) (keyword? c) (string? c))]
                     c)
            lits (concat consts (filter #(or (number? %) (keyword? %) (string? %)) xs))]
        (recur (into (pop todo) (map bodies called)) (into seen called) (into out lits)))
      out)))

(defn- bias-of
  "Per scalar type, the values to favour when generating: the literals,
  and each integer's neighbours, where a bound is decided."
  [lits]
  (let [ints (filter integer? lits)
        near (set (mapcat (fn [n] [(dec n) n (inc n)]) (conj ints 0)))]
    {'Int near
     'Nat (set (filter #(>= % 0) near))
     'Keyword (set (filter keyword? lits))
     'String (set (filter string? lits))}))

(declare lib-pairs)

(defn- bare-keyword?
  "x is a keyword with no namespace."
  [x]
  (and (keyword? x) (nil? (namespace x))))

(defn- destructured
  "Per local, the key a `{:keys [...]}` in forms binds it to: `{:keys
  [kind]}` gives kind :kind, so `(= kind :sale)` tests that key as `(=
  (:kind o) :sale)` does."
  [forms]
  (into {} (for [f (tree-seq coll? seq forms)
                 :when (map? f)
                 s (let [ks (get f :keys)] (when (vector? ks) ks))
                 :when (and (symbol? s) (nil? (namespace s)))]
             [s (keyword (name s))])))

(defn- keyword-field-read
  "The key form x reads, (:status j) or (get j :status), or a local
  names binds to it (destructured), else nil."
  [names x]
  (cond (and (seq? x) (bare-keyword? (first x)) (= 2 (count x))) (first x)
        (and (seq? x) (= 'get (first x)) (= 3 (count x)) (bare-keyword? (nth x 2))) (nth x 2)
        (symbol? x) (get names x)))

(defn- compared-keyword-pairs
  "[key keyword] for each field read form f compares with a keyword:
  (= :ready (:status j))."
  [names f]
  (when (contains? '#{= not= identical?} (first f))
    (let [xs (rest f)]
      (for [a xs b xs :let [k (keyword-field-read names a)] :when (and k (bare-keyword? b))] [k b]))))

(defn- case-keyword-pairs
  "[key keyword] for each keyword a case on a field read tests: (case
  (:status j) :done ...)."
  [names f]
  (when (= 'case (first f))
    (when-let [k (keyword-field-read names (second f))]
      (for [c (take-nth 2 (drop 2 f)) v (if (seq? c) c [c]) :when (bare-keyword? v)] [k v]))))

(defn- member-keyword-pairs
  "[key keyword] for each keyword of a set form f tests a field read
  against: (contains? #{:a :b} (:status j)), (#{:a :b} (:status j))."
  [names f]
  (cond
    (and (contains? '#{contains? get} (first f)) (set? (second f)) (keyword-field-read names (nth f 2 nil)))
    (for [v (second f) :when (bare-keyword? v)] [(keyword-field-read names (nth f 2)) v])
    (and (set? (first f)) (keyword-field-read names (second f)))
    (for [v (first f) :when (bare-keyword? v)] [(keyword-field-read names (second f)) v])))

(defn- assoc-keyword-pairs
  "[key keyword] for each keyword an assoc form f sets a key to."
  [f]
  (when (= 'assoc (first f))
    (for [[k v] (partition 2 (drop 2 f)) :when (and (bare-keyword? k) (bare-keyword? v))] [k v])))

(defn- keyword-field-pairs
  "[key keyword] for each keyword form f sets or tests a key's value
  against.  The kinds of form are told apart by their heads, so at most
  one of them gives pairs."
  [names f]
  (cond
    (map? f) (for [[k v] f :when (and (bare-keyword? k) (bare-keyword? v))] [k v])
    (seq? f) (concat (compared-keyword-pairs names f)
                     (case-keyword-pairs names f)
                     (member-keyword-pairs names f)
                     (assoc-keyword-pairs f))))

(defn field-strings
  "Per map key, the strings forms test that key's value against: (=
  \"Bob\" (:name p)).  A record's String field is drawn now and then from
  these, so the branch the test decides is taken."
  [forms]
  (let [names (destructured forms)]
    (reduce (fn [m [k v]] (update m k (fnil conj #{}) v))
            {}
            (for [f (tree-seq coll? seq forms)
                  :when (and (seq? f) (contains? '#{= not= identical?} (first f)))
                  a (rest f), b (rest f)
                  :let [k (keyword-field-read names a)]
                  :when (and k (string? b))]
              [k b]))))

(defn field-literals
  "Per map key, the keywords forms set or test that key's value against:
  (= :ready (:status j)), (case (:status j) :done ...), (assoc j :status
  :dead), {:status :ready}.  A record's Keyword field is drawn mostly from
  these, so a job is now and then :ready rather than one of every keyword
  the code names."
  [forms]
  (let [names (destructured forms)]
    (reduce (fn [m [k v]] (update m k (fnil conj #{}) v))
            {}
            (mapcat #(keyword-field-pairs names %) (tree-seq coll? seq forms)))))

(defn compared-fields
  "Per name, the map keys forms compare it against: (< now (:expires l))
  gives now #{:expires}.  A law's scalar of that name is drawn near
  that field of a record, the case the comparison decides."
  [forms]
  (let [field (fn [x] (cond (and (seq? x) (keyword? (first x)) (= 2 (count x))) (first x)
                            (and (seq? x) (= 'get (first x)) (= 3 (count x)) (keyword? (nth x 2))) (nth x 2)))
        pairs (fn [f]
                (when (and (seq? f) (contains? '#{< <= > >= = not= == compare} (first f)))
                  (let [xs (rest f)]
                    (for [a xs b xs
                          :let [k (field b)]
                          :when (and (symbol? a) (nil? (namespace a)) k)]
                      [a k]))))]
    (reduce (fn [m [a k]] (update m a (fnil conj #{}) k))
            {}
            (mapcat pairs (tree-seq coll? seq forms)))))

(defn- syntax-keywords
  "Each keyword of forms that is Clojure's syntax rather than a value, as
  often as it appears so: a destructuring map's :keys, :strs, :syms, :as
  and :or, a cond's :else, a for's or doseq's :let, :when and :while."
  [forms]
  (frequencies
    (for [f (tree-seq coll? seq forms)
          k (cond
              (and (map? f) (some #(contains? f %) [:keys :strs :syms :as]))
              (filter #{:keys :strs :syms :as :or} (keys f))
              (and (seq? f) (= 'cond (first f)))
              (filter #{:else} (take-nth 2 (rest f)))
              (and (seq? f) (contains? '#{for doseq} (first f)) (vector? (second f)))
              (filter #{:let :when :while} (take-nth 2 (second f))))]
      k)))

(defn code-seeds
  "Per scalar type, the values a target's code mentions -- its own and that
  of the project namespaces it requires, where the prover reads it too: its
  keyword literals and its integer literals with their neighbours.  A law
  generates these now and then, so a branch on `(= :normal reason)` or
  `(< n 3)` is reached even when the type is as wide as Keyword or Any.
  Strings are left out: a namespace's strings are mostly its docs."
  [target]
  (try
    (let [forms (remove #(head? % "ns") (mapcat second (lib-pairs target)))
          xs (tree-seq coll? seq forms)
          ;; a keyword met only as syntax, {:keys [..]}'s :keys, is no value the code tests
          syntax (syntax-keywords forms)
          kws (->> (filter #(and (keyword? %) (nil? (namespace %))) xs)
                   frequencies
                   (keep (fn [[k n]] (when (> n (get syntax k 0)) k)))
                   set)
          ints (set (filter #(and (integer? %) (<= -1000000000 % 1000000000)) xs))
          near (set (mapcat (fn [n] [(dec n) n (inc n)]) ints))]
      {'Keyword kws
       'Int near
       'Nat (set (filter #(>= % 0) near))
       'Any (into kws near)
       :writ.spec/fields (field-literals forms)
       :writ.spec/strings (field-strings forms)
       :writ.spec/compares (compared-fields forms)})
    (catch Throwable _ {})))

(def ^:private filter-size
  "The largest size a filtered generator draws at.  test.check's such-that
  grows the size by one each time its predicate refuses a value, so 5000
  refusals would draw vectors 5000 long."
  200)

(defn- starved-error [nm what]
  (ex-info (str "writ could not generate a value of refinement `" nm
                "`: its predicate rejected " what ". Refine its parts"
                " (a refined field, a narrower base type) so values are built"
                " to fit rather than filtered, or give it {:build f}, a fn of"
                " the spec that makes any value of its base one of it.")
           {:writ/error true}))

(def ^:private sizable
  "The size from which a filter's candidates count toward its starving."
  20)

(defn- filtered
  "gen/such-that, as test.check has it -- each refused candidate the next
  one drawn a size larger -- but no larger than filter-size.  A
  refinement's filter (opts from such-that-opts) also starves when fewer
  than one in 200 of its candidates of size 20 or more meet it, after 1000
  of them: the values it finds are the few small ones a random draw
  happens on, such as a receipt with no items, and a law tested on them
  tests little."
  [pred g {:keys [max-tries ex-fn] :as opts}]
  (let [nm (:writ.spec/name opts)
        big (atom [0 0])]
    (gen/->Generator
      (fn [rnd size]
        (loop [rnd rnd, size size, k 0]
          (when (>= k max-tries)
            (throw (ex-fn {:pred pred :gen g :max-tries max-tries})))
          (let [[r1 r2] (random/split rnd)
                sz (min size filter-size)
                tree ((:gen g) r1 sz)
                ok (pred (rose/root tree))]
            (when (and nm (>= sz sizable))
              (let [[t h] (swap! big (fn [[t h]] [(inc t) (if ok (inc h) h)]))]
                (when (and (>= t 1000) (< (* 200 h) t))
                  (throw (starved-error nm (str "all but " h " of the " t " candidates of size "
                                                sizable " or more"))))))
            (if ok
              (rose/filter pred tree)
              (recur r2 (inc size) (inc k)))))))))

(defn- such-that-opts
  "How hard to look for a value of a refinement.  A value can be rare --
  a tag and an exact score together -- so it tries many times, and says
  which refinement starved if it still finds none."
  [nm]
  {:max-tries 5000
   :writ.spec/name nm
   :ex-fn (fn [_] (starved-error nm "5000 candidates in a row"))})

(defn- pred-conjuncts
  "The conjuncts of predicate form f on var x, read through the spec's
  one-line helpers, (unpaid? o) as its body, up to 4 deep."
  [x helpers f depth]
  (cond
    (and (seq? f) (= 'and (first f))) (mapcat #(pred-conjuncts x helpers % depth) (rest f))
    (and (seq? f) (symbol? (first f)) (= [x] (vec (rest f))) (< depth 4))
    (if-let [[[p] body] (let [h (get helpers (symbol (name (first f))))]
                          (when (= 1 (count (first h))) h))]
      (pred-conjuncts x helpers (walk/postwalk-replace {p x} body) (inc depth))
      [f])
    :else [f]))

(defn- pinned-place
  "The place in var x's value form f reads: [:key k] for (:k x) or (get x
  :k), [:pos i] for (first x), (second x) or (nth x i), else nil."
  [x f]
  (when (and (seq? f) (= x (second f)))
    (let [[h _ b] f n (count f)]
      (cond (and (keyword? h) (= 2 n)) [:key h]
            (and (= 'get h) (keyword? b) (= 3 n)) [:key b]
            (and (= 'first h) (= 2 n)) [:pos 0]
            (and (= 'second h) (= 2 n)) [:pos 1]
            (and (= 'nth h) (nat-int? b) (= 3 n)) [:pos b]))))

(defn- pinnable-literal?
  "v is a literal a conjunct can pin a place to."
  [v]
  (or (keyword? v) (number? v) (string? v) (nil? v) (boolean? v)))

(defn- equality-pin
  "What (= a b) pins, given the places pa and pb that a and b read."
  [pa pb a b]
  (cond
    (and pa (pinnable-literal? b)) [:const pa b]
    (and (pinnable-literal? a) pb) [:const pb a]
    (and pa pb) [:copy pa pb]))

(defn- conjunct-pin
  "What conjunct f pins of var x's value: [:const place v] or [:copy to
  from], else nil."
  [x f]
  (let [[h a b] f n (count f)]
    (cond
      (and (= '= h) (= 3 n)) (equality-pin (pinned-place x a) (pinned-place x b) a b)
      (and (contains? '#{zero? nil? true? false?} h) (= 2 n) (pinned-place x a))
      [:const (pinned-place x a) (case h zero? 0 nil? nil true? true false? false)])))

(defn- count-place
  "The place whose count form f takes, (count (:k x)), else nil."
  [x f]
  (when (and (seq? f) (= 'count (first f)) (= 2 (count f)))
    (pinned-place x (second f))))

(defn- conjunct-size
  "What conjunct f ties of var x's value to a count: [:same-count pa pb] for
  (= (count a) (count b)), [:below p pa] for (< (:p x) (count a)) or (> (count a)
  (:p x)), else nil.  Neither adds a field, so a record keeps its key order."
  [x f]
  (let [[h a b] f]
    (when (= 3 (count f))
      (cond
        (= '= h) (let [pa (count-place x a) pb (count-place x b)] (when (and pa pb) [:same-count pa pb]))
        (= '< h) (let [p (pinned-place x a) pa (count-place x b)] (when (and p pa) [:below p pa]))
        (= '> h) (let [p (pinned-place x b) pa (count-place x a)] (when (and p pa) [:below p pa]))))))

(defn- place-get
  "The value at place [kind k] of v."
  [v [kind k]]
  (if (= :key kind) (get v k) (nth v k nil)))

(defn- place-put
  "v with y at place [kind k], or v itself when it has no such place."
  [v [kind k] y]
  (cond (and (= :key kind) (map? v)) (assoc v k y)
        (and (= :pos kind) (vector? v) (< k (count v))) (assoc v k y)
        :else v))

(defn- fit-size
  "v with the counts conjunct-size ties met: two vectors of one length cut to the
  shorter, an integer below a count taken modulo it (a count of 0 left alone)."
  [v [kind p q]]
  (case kind
    :same-count (let [a (place-get v p) b (place-get v q)]
                  (if (and (vector? a) (vector? b))
                    (let [n (min (count a) (count b))]
                      (-> v (place-put p (subvec a 0 n)) (place-put q (subvec b 0 n))))
                    v))
    :below (let [i (place-get v p) a (place-get v q)]
             (if (and (integer? i) (counted? a) (pos? (count a)))
               (place-put v p (mod i (count a)))
               v))))

(defn- fitting
  "A fn that sets the fields of a refinement's value that its predicate
  pins, or nil when it pins none: a conjunct (= :placed (:status o)) sets
  :status, (zero? (:paid o)) sets :paid to 0, (= (:paid o) (:total o))
  gives :paid the value of :total, and a tuple's (first t), (second t)
  and (nth t i) are positions.  The spec's one-line helpers are read
  through, (unpaid? o) as its body.  A conjunct on counts (conjunct-size)
  is met too: (= (count (:a o)) (count (:b o))) cuts both to the shorter,
  (< (:i o) (count (:a o))) takes :i modulo the count.  A value a random
  one of the base rarely meets is then built rather than filtered for; the
  predicate still judges it."
  [r tenv]
  (let [x (:var r)
        form (or (:pred-form r) (when-not (fn? (:pred r)) (:pred r)))
        cs (filter seq? (pred-conjuncts x (:writ.spec/helpers tenv {}) form 0))
        sets (keep #(conjunct-pin x %) cs)
        sizes (keep #(conjunct-size x %) cs)]
    (when (or (seq sets) (seq sizes))
      ;; the constants first, then the copies, so a copy of a set
      ;; field takes its set value; the lengths before the bounds on them
      (let [ordered (concat (filter #(= :const (first %)) sets) (filter #(= :copy (first %)) sets))
            sizes (concat (filter #(= :same-count (first %)) sizes) (filter #(= :below (first %)) sizes))]
        (fn [v]
          (if (or (map? v) (vector? v))
            (as-> v v
              (reduce (fn [v [kind to from]]
                        (place-put v to (if (= :const kind) from (place-get v from))))
                      v ordered)
              (reduce fit-size v sizes))
            v))))))

(defn- window-values
  "The values of integer base b in the window around 0 that meet pred."
  [b pred tenv]
  (filterv #(and (conforms? b % tenv) (try (pred %) (catch Throwable _ false)))
           (range (- int-window) (inc int-window))))

(defn- finite-window
  "The values of an integer refinement, when they all lie inside the
  window: none at its edges, so none past them."
  [ok]
  (when (and (seq ok) (not= (first ok) (- int-window)) (not= (peek ok) int-window))
    ok))

(defn- window-anchor
  "A value of integer base b meeting pred past the window: the spec's own
  numbers first, where such a range starts, then powers of ten and two."
  [b pred tenv]
  (let [cands (concat (:writ.spec/spec-ints tenv)
                      (for [k (range 3 19), sgn [1 -1], d [0 1 -1]] (+ d (* sgn (long (Math/pow 10 k)))))
                      (for [k (range 11 62), sgn [1 -1]] (* sgn (bit-shift-left 1 k))))]
    (first (filter #(try (and (conforms? b % tenv) (pred %)) (catch Throwable _ false)) cands))))

(defn- beyond-window-gen
  "Values of integer refinement nm with none near 0: a range past the
  window, such as (<= 5000 q).  Its values are found from one that is in
  it and drawn around it."
  [nm b pred tenv]
  (let [anchor (window-anchor b pred tenv)]
    (if-not anchor
      (fail! "refinement `" nm "` has no value between " (- int-window) " and " int-window
             ", nor at any number the spec names or any power of ten or two")
      (gen/frequency [[1 (gen/return anchor)]
                      [3 (filtered #(try (and (conforms? b % tenv) (pred %)) (catch Throwable _ false))
                                   (gen/fmap #(+ anchor %) gen/small-integer)
                                   (such-that-opts nm))]]))))

(defn- window-range-gen
  "Values of an integer refinement whose values ok all lie inside the window."
  [ok tenv]
  (let [lo (first ok) hi (peek ok)
        spread (if (= (count ok) (inc (- hi lo)))
                 ;; near either bound first, as test.check's sizes
                 ;; grow: the edges of a range are where code breaks
                 (gen/sized (fn [size]
                              (gen/one-of [(gen/choose lo (min hi (+ lo size)))
                                           (gen/choose (max lo (- hi size)) hi)])))
                 (gen/elements ok))
        ;; the bounds, and the spec's own numbers, where the code
        ;; decides things: a wall, a paddle's column, a cap
        ok-set (set ok)
        edges (vec (sort (filter ok-set (concat [(first ok) (peek ok)]
                                                (get-in tenv [:writ.spec/spec-ints] [])))))]
    (gen/frequency [[3 spread] [1 (gen/elements edges)]])))

(defn- int-refine-gen
  "Values of refinement r of integer base b: found once across a window
  and generated in its range, so a narrow range is never starved."
  [{:keys [name] :as r} b pred tenv]
  (let [ok (or (:writ.spec/window r) (window-values b pred tenv))]
    (cond
      (empty? ok) (beyond-window-gen name b pred tenv)
      (or (= (first ok) (- int-window)) (= (peek ok) int-window))
      (filtered pred (type->gen b tenv) (such-that-opts name))
      :else (window-range-gen ok tenv))))

(defn- index-refine-gen
  "Values of refinement nm of an index base, built a record at a time,
  each kept only when the index with it still meets pred, so a rule
  across the records -- no two bookings clash -- is met rather than
  filtered for.  A predicate that dropping a record can break is still
  filtered for, from what was built."
  [nm base pred tenv]
  (let [{k :key r :of u :unique} (kind/index-parts base)
        ok? #(try (boolean (pred %)) (catch Throwable _ false))
        built (gen/fmap (fn [rs]
                          (reduce (fn [m x]
                                    (let [m2 (assoc m (get x k) x)]
                                      (if (or (contains? m (get x k))
                                              (some (fn [f] (some #(= (get x f) (get % f)) (vals m))) u)
                                              (not (ok? m2)))
                                        m
                                        m2)))
                                  {} rs))
                        (index-records r k tenv))]
    (filtered ok? built (such-that-opts nm))))

(defn- refine-gen
  "Values of a refinement.  An integer one is found once across a window
  and generated in its range, so a narrow range is never starved; any
  other is its base's values, favouring the literals its predicate
  mentions, that satisfy the predicate."
  [{:keys [name base] :as r} pred tenv]
  (let [b (plain base)]
    (cond
      (contains? '#{Int Nat} b) (int-refine-gen r b pred tenv)
      (and (kind/index-type? base) (not (data-decl base tenv))) (index-refine-gen name base pred tenv)
      :else
      (let [g (type->gen base (assoc tenv :writ.spec/bias (:writ.spec/bias-of-refine tenv)))]
        (if-let [fit (fitting r tenv)]
          ;; set as the predicate pins it, and still judged by it and
          ;; by the base, whose own rule a set field may break
          (filtered #(and (conforms? base % tenv) (pred %)) (gen/fmap fit g) (such-that-opts name))
          (filtered pred g (such-that-opts name)))))))

(defn- int-leaves
  "Paths to the integers inside v, through maps and vectors: their
  values, never a map's keys."
  [v path]
  (cond
    (integer? v) [path]
    (map? v) (mapcat (fn [[k x]] (int-leaves x (conj path k))) v)
    (vector? v) (mapcat (fn [i x] (int-leaves x (conj path i))) (range) v)
    :else []))

(defn- at-boundaries
  "Values of g, and a third of the time with one integer inside set to a
  number the code or the spec compares against, or one either side of it:
  the inputs that tell `<` from `<=`.  A refinement's own generator never
  sees the law's seeds, and a value its :build makes is moved off them,
  so they are put back here.  A change that takes the value out of the
  refinement is undone."
  [g nums ok?]
  (if (empty? nums)
    g
    (gen/frequency
      [[2 g]
       [1 (gen/bind g (fn [v]
                        (let [paths (vec (int-leaves v []))]
                          (if (empty? paths)
                            (gen/return v)
                            (gen/fmap (fn [[p n]] (let [v2 (if (seq p) (assoc-in v p n) n)] (if (ok? v2) v2 v)))
                                      (gen/tuple (gen/elements paths) (gen/elements nums)))))))]])))

(defn- holds-keywords?
  "Whether a Keyword or an Any sits anywhere inside type t, through the
  refinements it names: the values a law's keyword seeds can change."
  [t tenv]
  (letfn [(walk [t seen]
            (let [t (plain t)
                  r (refinement t tenv)]
              (cond
                (contains? seen t) false
                r (walk (:base r) (conj seen t))
                (contains? '#{Keyword Any} t) true
                (map? t) (some #(walk % (conj seen t)) (concat (keys t) (vals t)))
                (coll? t) (some #(walk % (conj seen t)) t)
                :else false)))]
    (boolean (walk t #{}))))

(defn- remembering-starved
  "Generator g, which once it starves -- its filter finds no value -- fails
  every draw after with the same error at once, rather than looking as
  hard again for each law."
  [g]
  (let [starved (atom nil)]
    (gen/->Generator
      (fn [rnd size]
        (if-let [e @starved]
          (throw e)
          (try ((:gen g) rnd size)
               (catch clojure.lang.ExceptionInfo e
                 (when (:writ/error (ex-data e)) (reset! starved e))
                 (throw e))))))))

(defn- built-refine-gen
  "Values of refinement nm built by b, the spec's own fn or one of a spec
  it builds on, by alias, from values of its base, then checked by pred."
  [{nm :name b :build :as r} pred spec-ns tenv]
  (let [;; a record's is its target's map->R, loaded or not yet
        _ (when-let [n (namespace b)] (try (require (symbol n)) (catch Throwable _ nil)))
        build (some-> (ns-resolve (the-ns spec-ns) b) deref)]
    (when-not (fn? build)
      (fail! "refinement `" nm "` is built by `" b "`, which is not a fn of the spec"))
    (filtered #(try (and (conforms? (:base r) % tenv) (boolean (pred %))) (catch Throwable _ false))
              (gen/fmap build (type->gen (:base r) tenv))
              {:max-tries 100
               :ex-fn (fn [_] (ex-info (str "the :build of refinement `" nm "`, `" b
                                            "`, makes values its predicate rejects")
                                       {:writ/error true}))})))

(defn- refinement-tenv
  "tenv with refinement r of spec-ns added, and its generators.  bodies,
  spec-ints and boundary-nums are delays of what type-env-of finds once
  for all the spec's refinements."
  [spec-ns bodies spec-ints boundary-nums tenv {:keys [name pred-name] :as r}]
  (let [pred (deref (ns-resolve (the-ns spec-ns) pred-name))
        ;; an integer refinement's values near 0, found once:
        ;; its generator draws from them, and when they are
        ;; all of its values, a collection keyed by it is sized by them
        window (when (contains? '#{Int Nat} (plain (:base r)))
                 (window-values (plain (:base r)) pred tenv))
        tenv (assoc-in tenv [:writ.spec/refines name] (cond-> (assoc r :pred pred :pred-form (:pred r)
                                                            :spec-ns spec-ns)
                                               window (assoc :window (finite-window window))))
        bias (bias-of (literals (:pred r) spec-ns @bodies))
        ;; a law's draws favour the literals of the code it
        ;; runs, inside a refined value too: a job's :status
        ;; is now and then the :ready the code tests for
        gen-for (fn [seeds]
                  (let [tenv (cond-> tenv (seq seeds) (assoc :writ.spec/seeds seeds))
                        ok? #(try (and (conforms? (:base r) % tenv) (boolean (pred %)))
                                  (catch Throwable _ false))
                        g (if (:build r)
                            ;; built by the spec's own fn, then checked
                            (built-refine-gen r pred spec-ns tenv)
                            (refine-gen (cond-> r window (assoc :writ.spec/window window))
                                        pred (assoc tenv :writ.spec/bias-of-refine bias :writ.spec/spec-ints @spec-ints)))]
                    (remembering-starved (at-boundaries g @boundary-nums ok?))))]
    (let [g (gen-for nil)]
      (update-in tenv [:writ.spec/refines name] assoc
                 :gen g
                 ;; one generator where seeds change nothing:
                 ;; its count of refused candidates, which
                 ;; tells a starved refinement, is kept whole
                 :gen-for (if (holds-keywords? (:base r) tenv)
                            (memoize gen-for)
                            (constantly g))))))

(defn type-env-of
  "The data types and refinements of a spec entry.  Refinements sit under
  ::refines, apart from the data the prover and the static check read."
  [{:keys [data refines laws] :as e} spec-ns]
  (let [bodies (delay (into {} (for [f (book/read-forms (source-url spec-ns))
                                     :when (and (seq? f) (contains? '#{defn defn-} (first f)))]
                                 [(second f) f])))
        spec-ints (delay (let [ns (filter integer? (literals (concat (map :prop laws) (map :pred refines)
                                                                     (vals @bodies))
                                                             spec-ns @bodies))]
                           (vec (sort (distinct (mapcat (fn [n] [(dec n) n (inc n)]) ns))))))
        ;; the numbers the code and the spec mention, with their neighbours
        boundary-nums (delay (vec (sort (into (set @spec-ints)
                                              (get (code-seeds (:target e)) 'Int)))))]
    (reduce #(refinement-tenv spec-ns bodies spec-ints boundary-nums %1
                              ;; a record's values are built by the
                              ;; target's own map->R
                              (cond-> %2
                                (and (:record %2) (not (:build %2)) (:target e))
                                (assoc :build (symbol (str (:target e)) (str "map->" (:name %2))))))
            ;; the spec's one-line fns, which a refinement built to fit
            ;; reads its predicate through
            ;; the types of the specs it builds on, under its own
            (merge-with #(if (map? %1) (merge %1 %2) %2)
                        (or (:writ.spec/uses-tenv e) {})
                        (cond-> (tenv-of data) (seq refines) (assoc :writ.spec/helpers (one-line-helpers spec-ns))))
            refines)))

(defn type-env
  "The types a spec declares, for `sample` and `conforms?`."
  [spec-ns]
  (require spec-ns)
  (type-env-of (get @registry spec-ns) spec-ns))

(defn sample
  "`n` generated values of type `t`, for a look at what laws are run on.
  `tenv` is a type env, or a spec namespace whose types `t` may name:
  (sample 'Order 'my.spec 5).  A type qualified by its spec needs no env:
  (sample 'my.spec/Order) or (sample 'my.spec/Order 5)."
  ([t] (sample t {} 10))
  ([t tenv-or-n] (if (number? tenv-or-n) (sample t {} tenv-or-n) (sample t tenv-or-n 10)))
  ([t tenv n]
   (let [[t tenv] (cond (symbol? tenv) [t (type-env tenv)]
                        (and (qualified-symbol? t) (empty? tenv))
                        [(symbol (name t)) (type-env (symbol (namespace t)))]
                        :else [t tenv])]
     (gen/sample (type->gen t tenv) n))))

(defn assumed-names
  "name -> qualified name for the assumed fns, as a namespace with these
  aliases and refers names them: alias-qualified, referred, or in full."
  [{:keys [aliases refers] :as names} assumed]
  (merge (into {} (for [q assumed] [q q]))
         ;; a clojure.core fn the prover does not model, by its plain name
         ;; where the namespace reads it as core's; one it models keeps its
         ;; model
         (into {} (for [q assumed
                        :when (and (= "clojure.core" (namespace q))
                                   (not (contains? writ.prove.translate/core-fns (symbol (name q))))
                                   (core-name? names (symbol (name q))))]
                    [(symbol (name q)) q]))
         (into {} (for [[a lib] aliases, q assumed :when (= (str lib) (namespace q))]
                    [(symbol (str a) (name q)) q]))
         (into {} (for [[r q] refers :when (contains? assumed q)] [r q]))
         (into {} (for [q assumed :when (l/host-member? q)]
                    [(symbol (str "java.lang." (namespace q)) (name q)) q]))))

(defn- project-lib?
  "lib is a project namespace, not clojure's or jolt's."
  [lib]
  (not (re-find #"^(clojure|jolt)\." (str lib))))

(defn- defn-names-in
  "The names lib's source defines with defn or defn-, empty when it has
  no source on the classpath."
  [lib]
  (set (for [f (try (book/read-forms (source-url lib)) (catch Throwable _ nil))
             :when (and (seq? f) (contains? '#{defn defn-} (first f)))]
         (second f))))

(defn- lib-ref-map
  "Each alias-qualified or referred name a namespace with names uses, and
  each name it may give an assumed fn, to the fn it names."
  [{:keys [aliases refers] :as names} assumed]
  (merge
    (into {} (for [[a lib] aliases :when (project-lib? lib)
                   f (defn-names-in lib)]
               [(symbol (str a) (str f)) (symbol (str lib) (str f))]))
    (into {} (for [[r q] refers :when (project-lib? (symbol (namespace q)))] [r q]))
    (assumed-names names assumed)))

(defn- misplaced?
  "Is the fn named nm of loaded namespace n defined elsewhere than forms' last top-level
  definition of it (lines, writ.source/definition-lines), so that is not the code that runs?"
  [n lines nm]
  (when-let [v (some-> (find-ns n) (ns-resolve nm))]
    (and (var? v) (= n (ns-name (:ns (meta v)))) (some? (source/misplaced v lines)))))

(defn- ns-lib-pair
  "{:pair [n forms refers] :deps [lib ...]} for namespace n, deps the
  project namespaces it requires, or nil when n has no source with an ns
  form."
  [n assumed]
  (let [forms (try (book/read-forms (source-url n)) (catch Throwable _ nil))
        ;; a multi-arity defn read as a defn per arity, as the static
        ;; check reads it; source it cannot split is read as it is, and
        ;; its multi-arity fns stay outside
        ;; and a closed multimethod as the one fn it dispatches with
        lines (source/definition-lines forms)
        ;; a fn some other form defined is the code of that form, not of the defn read here
        forms (remove #(and (seq? %) (contains? '#{defn defn- defmulti defmethod} (first %))
                            (symbol? (second %)) (misplaced? n lines (second %)))
                      forms)
        forms (try (arity/split-forms (multi/expand-forms forms) n) (catch Throwable _ forms))
        nsf (first (filter #(head? % "ns") forms))]
    (when nsf
      (let [{:keys [aliases refers] :as names} (ns-names nsf)
            libs (distinct (concat (vals aliases) (map (comp symbol namespace) (vals refers))))]
        ;; an assumed fn has no definition here, whatever its source
        ;; says: a component is read through its spec, not its code
        {:deps (filter project-lib? libs)
         :pair [n (vec (remove #(and (seq? %) (contains? '#{defn defn-} (first %))
                                     (contains? assumed (symbol (str n) (str (second %)))))
                               forms))
                (lib-ref-map names assumed)]}))))

(defn lib-pairs
  "The target and the project namespaces it requires, transitively, as
  prover pairs [ns forms refers]: refers maps each alias-qualified or
  referred name a namespace uses to the fn it names.  A required namespace
  whose source is not on the classpath -- clojure.core's, jolt's, a
  library's jar -- is left out, and a call into it stays outside, unless
  the spec assumes it: an assumed fn, named any way a namespace may name
  it, is a call the prover keeps, with no definition to unfold."
  ([target] (lib-pairs target #{}))
  ([target assumed]
  (loop [todo [target], seen #{}, out []]
    (if-let [n (first todo)]
      (let [p (when-not (contains? seen n) (ns-lib-pair n assumed))]
        (if p
          (recur (concat (rest todo) (:deps p)) (conj seen n) (conj out (:pair p)))
          (recur (rest todo) (conj seen n) out)))
      out))))
