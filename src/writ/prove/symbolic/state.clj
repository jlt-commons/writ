(ns writ.prove.symbolic.state
  "The state symbolic evaluation keeps: fresh variables and their
  definitions, constant codes, the path the evaluation is on, the throws
  noted on it and the facts known there, and the arithmetic of the terms
  they are made of."
  (:require [writ.prove.term :as t]
            [writ.solve :as solve]
            [writ.work :as work]))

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

(defn conj-f [a b]
  (cond (true? a) b (true? b) a (or (false? a) (false? b)) false :else [:and a b]))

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

(defn path-used! [st] (swap! st update :path-used (fnil inc 0)))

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

(defn unreachable?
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

(defn path-atoms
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

(defn flat
  "The solver terms of an element, part by part, or nil when it has a
  part no predicate can take."
  [v]
  (cond (contains? v :int) [(:int v)]
        (contains? v :const) [(:const v)]
        (:vec v) (let [ps (map flat (:vec v))] (when (every? some? ps) (vec (apply concat ps))))
        :else nil))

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

;; --- canonical term interning and equality -------------------------------------

(defn- make-interner []
  {:visited (java.util.IdentityHashMap.)
   :by-key (java.util.HashMap.)
   :id-of (java.util.IdentityHashMap.)
   :counts (java.util.IdentityHashMap.)
   :vars-of (java.util.HashMap.)
   :next-id (volatile! 0)})

(defn- interner [st]
  (or (:intern @st)
      (let [it (make-interner)]
        (swap! st assoc :intern it)
        it)))

(defn- intern-key-part [id-of c]
  (cond
    (vector? c) [::id (.get id-of c)]
    ;; 0.0 and -0.0 are =, and NaN is not = to itself
    (float? c) [::flt (str c)]
    :else c))

(defn- intern-node [it x]
  (let [{:keys [visited by-key id-of next-id]} it]
    (letfn [(go [n]
              (cond
                (not (vector? n)) n
                (.containsKey visited n) (.get visited n)
                :else
                (let [cs (mapv go n)
                      k (mapv #(intern-key-part id-of %) cs)
                      canon (or (.get by-key k)
                                (let [id (vswap! next-id inc)]
                                  (.put id-of cs id)
                                  (.put by-key k cs)
                                  cs))]
                  (.put visited n canon)
                  canon)))]
      (go x))))

(defn- count-term-refs! [it roots]
  (let [counts (:counts it)
        seen (java.util.IdentityHashMap.)
        inc! (fn [v] (when (vector? v) (.put counts v (inc (or (.get counts v) 0)))))]
    (letfn [(walk [x]
              (when (and (vector? x) (not (.containsKey seen x)))
                (.put seen x true)
                (if (= :if (first x))
                  (let [[_ tc th el] x]
                    (inc! tc) (walk tc)
                    (when-not (identical? tc th) (inc! th) (walk th))
                    (when-not (identical? tc el) (inc! el) (walk el)))
                  (doseq [c x] (inc! c) (walk c)))))]
      (doseq [r roots]
        (inc! r)
        (walk r)))))

(defn intern-terms!
  "Canonicalize terms ts into st's interner so equal subterms share one
  object, and record each canonical subterm's reference count across ts.
  A goal read back from a proof bundle has each shared part written out
  apart; interning turns both into the same DAG."
  [st ts]
  (let [it (interner st)
        ts' (mapv #(intern-node it %) ts)]
    (count-term-refs! it ts')
    ts'))

(defn intern-cached!
  "Intern term once under [slot k] on st, returning the canonical DAG."
  [st slot k term]
  (if-let [cached (get-in @st [slot k])]
    cached
    (let [[t] (intern-terms! st [term])]
      (swap! st assoc-in [slot k] t)
      t)))

(defn cached-vars
  "Free variables of interned term x (id in it), cached on it."
  [it id x]
  (let [vm (:vars-of it)]
    (or (.get vm id)
        (let [vs (t/vars x)]
          (.put vm id vs)
          vs))))

(defn- same-term-structural? [a b]
  (let [found (delay (java.util.IdentityHashMap.))
        partners (fn [a] (or (.get @found a)
                             (let [m (java.util.IdentityHashMap.)] (.put @found a m) m)))]
    (letfn [(same? [a b]
              (cond
                (identical? a b) true
                (and (vector? a) (vector? b)) (and (= (count a) (count b)) (same-parts? a b))
                (or (vector? a) (vector? b)) false
                ;; 0.0 and -0.0 are =, and NaN is not = to itself
                (and (float? a) (float? b)) (= (str a) (str b))
                :else (= a b)))
            (same-parts? [a b]
              (or (.containsKey (partners a) b)
                  (when (every? #(same? (nth a %) (nth b %)) (range (count a)))
                    (.put (partners a) b true)
                    true)))]
      (boolean (same? a b)))))

(defn same-term?
  "Are a and b one term?  By what they hold, not by being one object: a goal
  read back from a proof bundle has each shared part written out apart, and
  must give the formula its certificate was made for.  On interned vectors
  from st, identity is already equality."
  ([a b] (same-term? nil a b))
  ([st a b]
   (let [id-of (when st (:id-of (:intern @st)))]
     (if (and id-of (vector? a) (vector? b) (.containsKey id-of a) (.containsKey id-of b))
       (identical? a b)
       (same-term-structural? a b)))))

(defn- nonneg-from-formula [f]
  (when (and (vector? f) (= 3 (count f)))
    (let [[op a b] f]
      (cond (and (= :<= op) (integer? a) (>= a 0)) b
            (and (= :< op) (integer? a) (>= a -1)) b
            (and (= :>= op) (integer? b) (>= b 0)) a
            (and (= :> op) (integer? b) (>= b -1)) a))))

(defn nonneg-facts [st]
  (let [{:keys [assumed defs]} @st]
    (into #{} (keep nonneg-from-formula) (concat assumed defs))))

(defn nonneg-term? [known def-of t]
  (cond
    (integer? t) (>= t 0)
    (contains? known t) true
    (symbol? t) (if-let [d (get def-of t)] (nonneg-term? known def-of d) false)
    (not (vector? t)) false
    :else (case (first t)
            (:+ :*) (every? #(nonneg-term? known def-of %) (rest t))
            :max (boolean (some #(nonneg-term? known def-of %) (rest t)))
            :ite (and (nonneg-term? known def-of (nth t 2))
                      (nonneg-term? known def-of (nth t 3)))
            :abs true
            false)))

(defn index-eq-guards
  "Map from unordered term pair #{a b} to guard formulas g from
  [:=> g [:= a b]] definitions in defs."
  [defs]
  (reduce (fn [m f]
            (if (and (vector? f) (= :=> (first f)) (= 3 (count f)))
              (let [g (nth f 1)
                    c (nth f 2)]
                (if (and (vector? c) (= := (first c)) (= 3 (count c)))
                  (update m #{(nth c 1) (nth c 2)} (fnil conj []) g)
                  m))
              m))
          {} defs))

(defn- syntactically-false? [f]
  (or (false? f)
      (and (vector? f) (= :and (first f))
           (let [args (rest f)]
             (or (some false? args)
                 (boolean (some (fn [a] (and (vector? a) (= :not (first a))
                                             (some #(= % (second a)) args)))
                                args)))))))

(defn- conformity-expand-node [def-of out p]
  (cond
    (and (vector? p) (= :or (first p)))
    (let [live (remove #(or (syntactically-false? %) (path-contradicts? out %)) (rest p))]
      (when (= 1 (count live)) [(first live)]))
    (and (vector? p) (= :not (first p))
         (vector? (second p)) (= :not (first (second p))))
    [(second (second p))]
    (symbol? p)
    (when-let [d (get def-of p)] [d])))

(defn expand-guard-atoms [def-of atoms g]
  (expand-atoms def-of atoms [g] conformity-expand-node))

(defn atoms-entail?
  "Does expanded atom set `atoms` (with `def-of`) syntactically entail `g`?"
  ([def-of atoms g] (atoms-entail? def-of atoms g #{}))
  ([def-of atoms g seen]
   (cond
     (true? g) true
     (contains? atoms g) true
     (contains? seen g) false
     (and (vector? g) (= :and (first g)))
     (every? #(atoms-entail? def-of atoms % seen) (rest g))
     (and (vector? g) (= :or (first g)))
     (boolean (some #(atoms-entail? def-of atoms % seen) (rest g)))
     (symbol? g)
     (if-let [d (get def-of g)]
       (atoms-entail? def-of atoms d (conj seen g))
       false)
     :else false)))
