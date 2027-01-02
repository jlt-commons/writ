(ns writ.prove.symbolic
  "Symbolic evaluation of a goal into one formula for writ.solve.

  Rewriting a goal splits it at every if, and a step fn with a dozen
  conditions makes thousands of cases.  Here the goal is run once, on
  symbolic values, the way Rosette runs a program: the two branches of an
  if are both run, and their values are merged under the test.  Merging
  keeps the result small -- two integers merge into one, defined once as
  an if of the two, two vectors of one length merge element by element --
  and only values of different shapes, a data value whose constructor
  depends on the branch, are kept apart, as a union of guarded values.

  A value is one of

    {:int t}           an integer, t a solver term
    {:bool f}          true or false, f a solver formula
    {:const t}         a keyword, string, char or symbol, t its code;
                       :ctype :keyword, :string, :char or :symbol when it
                       is known which
    {:nil}
    {:vec [v ...]}     a sequential value of known length; :kind :vector
                       when it is known to be a vector, :seq when it is
                       known not to be, absent when either may be
    {:opaque t}        a value of type Any that is none of the shapes
                       here: a double, a map, a collection of unknown
                       length.  It can only be passed along and compared
                       with another opaque value (t is its code); any
                       other use of it gives up.  :seq when it is known to
                       be a seq, as the rest of a value is
    {:map [[p k v] ...]}  a map: entry k -> v is in it when formula p
                       holds; the keys of the entries present are distinct,
                       so a lookup, an assoc and equality need no search.
                       Keys may be symbolic.  Its entries have no order, as
                       a Clojure map's do not: keys and vals are seqs drawn
                       from a set.  :rest r marks a record's value, which
                       may hold keys its record does not name, r standing
                       for them: a lookup, an assoc or a dissoc of a key it
                       does not name, anything that walks every entry, and
                       equality with a map of another rest give up.
                       Those entries may hold a NaN, unequal to itself,
                       so two maps of one rest are = only where both are
                       the variable's own object (:ident, which = meets
                       first) or the entries are each = to themselves
    {:set {...}}       a set, or a seq drawn from one: :mem gives the
                       formula for 'x is in it'; :elems, when it is
                       finite, its elements as [guard v]; :elem a value
                       shaped like its elements
    {:amap m}          a map of unknown size, of keys of type :kt and values
                       of type :vt (see 'maps of any size' below)
    {:seqv s}          a vector of unknown length: a slice of a base array
                       and known elements after it (see 'sequences' below)
    {:view v}          the elements of a map of unknown size or of a vector
                       of unknown length, filtered and mapped
    {:fn f}            a fn value: f takes a vector of values
    {:union [[g v] ...]}  v where formula g holds; the gs are disjoint
    :bottom            a throw

  A set of unknown size -- a variable of type (Set T) -- is a predicate
  the solver knows nothing about: x is in it when the predicate holds of
  x.  The image of such a set under a translation, a fn adding a fixed
  offset to each part of an element, is the predicate at x minus the
  offset.  Two sets are equal when an element the solver may choose
  freely is in both or in neither: extensionality, read the same way in a
  goal or a hypothesis.

  A constant's code is fixed per distinct literal; a variable of a type
  of constants is an integer the solver may give any value, so it may
  equal any literal, or none.  That can only add models, never remove
  one, so a formula found valid holds of the code.

  What is outside -- recursion, collections of unknown length, fns as
  values -- makes the evaluation give up, and the goal is left to the
  rest of the prover.  Proofs are for every input on which the terms
  return: a branch that throws is never taken, so merging it with a value
  is that value.

  `formula` is deterministic, so the proof checker rebuilds it and checks
  the solver's certificate for it."
  (:require [writ.prove.term :as t :refer [head]]
            [writ.prove.rewrite :as rw]
            [writ.solve :as solve]
            [writ.prove.symbolic.state :refer [state code! conj-f with-pol intern-terms! same-term?]]
            [writ.prove.symbolic.value :as value :refer [const? rebuild]]
            [writ.prove.symbolic.unbounded :refer [plain-type template max-gen view-base]]
            [writ.prove.symbolic.vars :refer [var-value]]
            [writ.prove.symbolic.coll :refer [apply-fn]]
            [writ.prove.symbolic.signature :refer [fn-sig view-sig]]
            [writ.prove.symbolic.views :refer [view-at]]
            [writ.prove.symbolic.evaluate :as evaluate]))

(declare pin decode prove*)

(def ^:dynamic *why*
  "When bound to an atom, collects why evaluations gave up, for debugging."
  nil)

(def ^:dynamic *profile*
  "When bound to an atom, collects quantified-instantiation profiles."
  nil)

(def truth
  "The formula for 'v is truthy'."
  value/truth)

(def merge-values
  "The value that is a when c holds and b otherwise."
  value/merge-values)

(def ev
  "The value of term x under env, symbol -> value."
  evaluate/ev)

(def ^:private max-instances
  "The most instances of quantified facts one goal's formula is given."
  200)

(defn- successive-integers? [events]
  (let [xs (sort-by :round (filter (comp integer? :key) events))]
    (boolean
      (some (fn [[a b]]
              (and (= (:round b) (inc (:round a)))
                   (or (= (:key b) (inc (:key a)))
                       (= (:key b) (dec (:key a))))))
            (partition 2 1 xs)))))

(defn- profile-of [st]
  {:total (:instances @st 0)
   :rounds (:instantiation-rounds @st 0)
   :saturated (pos? (:pending-instances @st 0))
   :quantifiers
   (vec
    (for [[i q] (map-indexed vector (:quants @st))
          :let [events (get-in @st [:instance-rounds i] [])
                ks (mapv :key events)
                f (:f q)]]
      {:view (or (view-sig (:view q)) (:view q))
       :fn (or (fn-sig f) (:term f) (:named f) (:derived f) :unknown)
       :count (count events)
       :generation (:gen q)
       :examples (vec (take 3 ks))
       :numeric-loop-warning (successive-integers? events)}))})

(defn- record-profile! [profile]
  (when (and *profile* profile)
    (swap! *profile*
           (fn [p]
             (-> p
                 (update :total (fnil + 0) (:total profile))
                 (update :rounds (fnil max 0) (:rounds profile))
                 (update :saturated #(or % (:saturated profile)))
                 (update :quantifiers (fnil into []) (:quantifiers profile)))))))

(defn- unread!
  "Rethrow ex unless it is evaluation giving up or a throw: an instance
  that reads what evaluation cannot is left out."
  [ex]
  (when-not (or (::outside (ex-data ex)) (::throws (ex-data ex))) (throw ex)))

(defn- instance-todo
  "[i q x]: each quantified test q, by its place i, at each key x its map
  is read at where it is not yet instantiated."
  [st]
  (let [has-hyps? (:has-hyps @st)]
    (for [[i q] (map-indexed vector (:quants @st))
          :when (<= (:gen q) (if (and has-hyps? (= :pos (:pol q))) (inc max-gen) max-gen))
          :let [src (:src (:view (:view q)))
                [base] (view-base (:view q))
                keys (distinct (concat (get-in @st [:ground (:id base) (:args base)])
                                       (when (:amap src) (map second (:stores (:amap src))))))]
          x keys
          :when (not (contains? (get-in @st [:instanced i]) x))]
      [i q x])))

(defn- prefix-steps!
  "A prefix aggregate's step at each index its vector is read at.  A step taken in
  round r reads at generation r: the indices it reads seed later steps and instances
  only while that is within max-gen, as an instance's reads do, so steps that read new
  indices (a vector's frame, an equality at each index) do not chain forever."
  [st round]
  (let [taken (atom 0)]
    (doseq [[i {:keys [base fact]}] (map-indexed vector (:prefixes @st))
            x (get-in @st [:ground (:id base) (:args base)])
            :when (and (contains? x :int) (not (contains? (get-in @st [:prefixed i]) x)))]
      (swap! taken inc)
      (swap! st #(-> % (update-in [:prefixed i] (fnil conj #{}) x) (assoc :gen round)))
      (try (let [f (fact (:int x))] (swap! st update :defs conj f))
           (catch clojure.lang.ExceptionInfo ex (unread! ex))
           (finally (swap! st assoc :gen 0))))
    @taken))

(defn- count-floors!
  "A count is at least 1 where its view has an element."
  [st]
  (doseq [[i {:keys [c view]}] (map-indexed vector (:counts @st))
          :let [[base] (view-base view)]
          x (get-in @st [:ground (:id base) (:args base)])
          :when (not (contains? (get-in @st [:counted i]) x))]
    (swap! st update-in [:counted i] (fnil conj #{}) x)
    (try (let [[in] (view-at st view x)]
           (swap! st update :defs conj [:=> in [:<= 1 c]]))
         (catch clojure.lang.ExceptionInfo ex (unread! ex)))))

(defn- instance!
  "Quantified test q's holding side at key x, in round round."
  [st round [i q x]]
  (swap! st #(-> % (update-in [:instanced i] (fnil conj #{}) x)
                 (update-in [:instance-rounds i] (fnil conj []) {:round round :key x})
                 (update :instances (fnil inc 0))))
  (swap! st assoc :gen (inc (:gen q)))
  (try
    (let [[c e] (view-at st (:view q) x)
          body (with-pol st (if (= :pos (:pol q)) :pos :both) #(truth (apply-fn st (:f q) [e])))]
      (swap! st update :defs conj [:=> (:b q) [:=> c body]]))
    (catch clojure.lang.ExceptionInfo ex (unread! ex))
    (finally (swap! st assoc :gen 0))))

(defn- ground-keys-of [st base src]
  (vec (distinct (concat (get-in @st [:ground (:id base) (:args base)])
                         (when (:amap src) (map second (:stores (:amap src))))))))

(defn- emit-instance!
  "Run thunk at generation gen; if it returns a formula, append it to :defs,
  ignoring evaluation give-ups and throws."
  [st gen thunk]
  (swap! st assoc :gen gen)
  (try (when-let [fact (thunk)] (swap! st update :defs conj fact))
       (catch clojure.lang.ExceptionInfo ex (unread! ex))
       (finally (swap! st assoc :gen 0))))

(defn- pair-steps!
  "Pairwise-universal facts (distinctness, sortedness) instantiated at
  each pair of ground keys of their base, and against any suffix elements."
  [st]
  (let [taken (atom 0)
        cap max-instances]
    (doseq [[i {:keys [base src gen at-key at-pair]}] (map-indexed vector (:pair-quants @st))
            :when (and (<= gen max-gen) (< @taken cap))
            :let [ks (vec (take 16 (ground-keys-of st base src)))]]
      (when at-key
        (doseq [x ks
                :while (< @taken cap)
                :when (not (contains? (get-in @st [:pair-key-instanced i]) x))]
          (swap! taken inc)
          (swap! st update-in [:pair-key-instanced i] (fnil conj #{}) x)
          (emit-instance! st (inc gen) #(at-key x))))
      (when at-pair
        (doseq [a (range (count ks))
                b (range (inc a) (count ks))
                :while (< @taken cap)
                :let [x (nth ks a) y (nth ks b) pk [x y]]
                :when (not (contains? (get-in @st [:pair-instanced i]) pk))]
          (swap! taken inc)
          (swap! st update-in [:pair-instanced i] (fnil conj #{}) pk)
          (emit-instance! st (inc gen) #(at-pair x y)))))
    @taken))

(defn- key-steps!
  "Per-key steps (backward sort membership, fold bisimulation) instantiated at
  each ground key of their base, bounded by generation as prefix-steps! is."
  [st round]
  (let [taken (atom 0)]
    (doseq [[i {:keys [base src fact]}] (map-indexed vector (:key-steps @st))
            x (take 16 (ground-keys-of st base src))
            :when (not (contains? (get-in @st [:key-stepped i]) x))]
      (swap! taken inc)
      (swap! st update-in [:key-stepped i] (fnil conj #{}) x)
      (emit-instance! st (inc round) #(fact x)))
    @taken))

(defn- instantiate!
  "Each quantified test's holding side, at each key the formula reads its
  map at, until no key is new: an instance can read the map at another
  key, or another map.  An instance that reads what evaluation cannot is
  left out -- one fact fewer, which only weakens what is assumed."
  [st]
  (let [throws (:throws @st) path (:path @st) total (:total @st)]
    (swap! st assoc :path [] :total false)
    (try
      (loop [round 0]
        (swap! st update :instantiation-rounds (fnil inc 0))
        ;; the steps and floors first: what they read is where the
        ;; quantifiers are instantiated this round
        (let [stepped (prefix-steps! st round)
              kstepped (key-steps! st round)
              paired (pair-steps! st)
              _ (count-floors! st)
              todo (instance-todo st)]
          ;; a step can read an index another step is taken at: on while either has work
          (if-not (and (or (seq todo) (pos? stepped) (pos? kstepped) (pos? paired))
                       (< round 6) (< (:instances @st 0) max-instances))
            ;; what is left undone at the cap, for a profile's saturation flag
            (swap! st assoc :pending-instances (count todo))
            (do
              (doseq [item todo :while (< (:instances @st 0) max-instances)]
                (instance! st round item))
              (recur (inc round))))))
      (finally (swap! st assoc :throws throws :path path :total total)))))

;; --- goals ------------------------------------------------------------------------

(declare and-form? verify-whole prove-parts)

(defn- and-parts
  "Hypothesis h as the parts of the ands it is made of: each holds when h does."
  [h]
  (if (and-form? h) (concat (and-parts (nth h 1)) (and-parts (nth h 2))) [h]))

(defn formula
  "{:formula :decls} saying that under hyps, goal g is truthy, for every
  value of the typed variables -- and, when opts has :total, that its
  evaluation never throws; nil when some part is outside."
  [{:keys [types defs tenv total rets trusted-rets trusted-used requires profile params total-fns
           generalized?]} hyps g]
  (try
    (let [st (state)
          facts (atom [])
          _ (swap! st assoc :defs-of defs :tenv tenv :total false :rets (or rets {})
                   :trusted-rets (or trusted-rets {}) :trusted-used trusted-used
                   :requires (or requires {}) :params (or params {}) :total-fns (or total-fns {})
                   ;; a generalised goal's variable stands for a call at each
                   ;; place it is, each an object of its own (value/ident)
                   :no-ident (boolean generalized?))
          ;; each part of an and on its own, so that one walk's assumption
          ;; is not made of the parts that need none; intern equal subterms
          ;; once so a goal read back from a bundle gives the same DAG
          interned (intern-terms! st (cons g (mapcat and-parts hyps)))
          g (first interned)
          hp (subvec interned 1)
          occurs (reduce into (t/vars g) (map t/vars hp))
          env (into {} (for [v (sort-by str (keys types)) :when (contains? occurs v)]
                         [v (var-value st facts (get types v) tenv v)]))
          ;; each variable's value is known to be of its type: a call taken
          ;; at a fn's totality may be passed one as is
          _ (swap! st assoc :typed-values (into {} (for [[v sv] env] [sv (plain-type (get types v))])))
          ;; what a hypothesis may assume when it prunes a branch or asks
          ;; whether a key is forced: its variables' facts, which the formula
          ;; assumes too (a variable of (Or "a" "b") is one of a record's
          ;; keys, writ-c7d.127)
          _ (swap! st assoc :assumed (vec @facts))
          ;; a hypothesis it cannot read is left out.  A proof without it
          ;; holds with it -- assuming less proves more -- and what a search
          ;; for a counterexample finds is run on the code before it is
          ;; believed
          ;; a walk of every entry of a record's value is exact where it holds no
          ;; key it does not name (value/walk!): a hypothesis says its value
          ;; only there, and the goal asks for that too
          walked (fn [f] (swap! st assoc :walks #{})
                   (let [r (f) ws (:walks @st)]
                     (swap! st assoc :walks nil)
                     [r (sort-by pr-str ws)]))
          hs (vec (keep #(try (let [[h ws] (walked (fn [] (with-pol st :pos (fn [] (truth (ev st env %))))))]
                                (if (seq ws) [:=> (into [:and] ws) h] h))
                              (catch clojure.lang.ExceptionInfo e
                                (swap! st assoc :walks nil)
                                (if (::outside (ex-data e)) nil (throw e))))
                        hp))
          ;; what the goal may assume when it prunes a branch
          _ (swap! st assoc :assumed (into (vec @facts) hs) :has-hyps (boolean (seq hs)))
          ;; only what the goal throws on counts: a hypothesis that throws
          ;; is one the law does not assume
          _ (swap! st assoc :throws [] :total total)
          goal (let [[gl ws] (walked (fn [] (with-pol st :neg (fn [] (truth (ev st env g))))))]
                 (if (seq ws) (into [:and] (concat ws [gl])) gl))
          ;; the quantified facts, at the keys the formula reads
          _ (instantiate! st)
          throws (into [:or false] (:throws @st))
          goal (if total [:and [:not throws] goal] goal)]
      {:formula [:=> (into [:and true] (concat @facts (:defs @st) hs)) goal]
       :decls (:decls @st)
       :used (or (:used @st) #{})
       :env env
       :codes (:codes @st)
       :throws throws
       :st st
       :profile (when profile (profile-of st))})
    (catch clojure.lang.ExceptionInfo e
      (cond
        (::outside (ex-data e)) (do (when *why* (swap! *why* conj (ex-message e))) nil)
        ;; a throw outside any alternative: give the goal back
        (::throws (ex-data e)) nil
        :else (throw e)))))

(defn- pin-vec
  "The formula saying sequence value v is the concrete sequence x."
  [st v x]
  (if (and (sequential? x) (= (count x) (count (:vec v)))
           (case (:kind v) :vector (vector? x) :seq (not (vector? x)) true))
    (reduce conj-f true (map #(pin st %1 %2) (:vec v) x))
    false))

(defn- pin-opaque
  "The formula saying opaque value v is the concrete value x."
  [st v x]
  (if (or (integer? x) (boolean? x) (const? x) (nil? x))
    false
    [:= (:opaque v) (code! st [::opaque x])]))

(defn- pin
  "The formula saying symbolic value v is the concrete value x."
  [st v x]
  (cond
    (= :bottom v) false
    (:union v) (into [:or] (for [[g a] (:union v)] (conj-f g (pin st a x))))
    (contains? v :int) (if (integer? x) [:= (:int v) x] false)
    (contains? v :bool) (if (boolean? x) (if x (:bool v) [:not (:bool v)]) false)
    (contains? v :const) (if (const? x) [:= (:const v) (code! st x)] false)
    (:nil v) (nil? x)
    (:vec v) (pin-vec st v x)
    (contains? v :opaque) (pin-opaque st v x)
    :else false))

(defn agrees?
  "Does the formula for term g agree with running it, at the concrete
  values of its variables in env?  For testing the evaluator: with the
  variables pinned to those values, the formula must say g is truthy
  exactly when it is.  :outside when the evaluation gives up."
  [{:keys [types defs tenv]} g env]
  (try
    (let [st (state)
          facts (atom [])
          _ (swap! st assoc :defs-of defs :tenv tenv)
          [g] (intern-terms! st [g])
          vals (into {} (for [v (sort-by str (keys types))]
                          [v (var-value st facts (get types v) tenv v)]))
          goal (truth (ev st vals g))
          actual (try (boolean (t/evaluate g env)) (catch Throwable _ ::threw))
          pins (reduce conj-f true (for [[v x] env] (pin st (get vals v) x)))
          f [:=> (into [:and true pins] (concat @facts (:defs @st)))
             (if (= ::threw actual) true [:iff goal actual])]]
      (= :valid (:result (solve/valid? f (:decls @st) {:budget 20000}))))
    (catch clojure.lang.ExceptionInfo e
      (if (::outside (ex-data e)) :outside (throw e)))))

(defn throws-agree?
  "Does the throw condition for term g agree with running it, at the
  concrete values in env?  For testing the evaluator, like agrees?."
  [{:keys [types defs tenv]} g env]
  (try
    (let [st (state)
          facts (atom [])
          _ (swap! st assoc :defs-of defs :tenv tenv)
          [g] (intern-terms! st [g])
          vals (into {} (for [v (sort-by str (keys types))]
                          [v (var-value st facts (get types v) tenv v)]))
          _ (ev st vals g)
          throws (into [:or false] (:throws @st))
          threw (try (t/evaluate g env) false (catch Throwable _ true))
          pins (reduce conj-f true (for [[v x] env] (pin st (get vals v) x)))
          f [:=> (into [:and true pins] (concat @facts (:defs @st))) [:iff throws threw]]]
      (= :valid (:result (solve/valid? f (:decls @st) {:budget 20000}))))
    (catch clojure.lang.ExceptionInfo e
      (if (::outside (ex-data e)) :outside (throw e)))))

(def budget
  "Decisions the solver may make on a goal evaluated whole.  pong's
  win and play-step laws take more than 5000."
  20000)

(def ^:private max-formula-size
  "The nodes of a formula, written out, the solver is given.  Its parts are
  shared -- two calls of a fn hold one body's throws -- but the solver
  reads it written out, and a recursion that calls itself twice doubles it
  a level, past any memory.  The largest proved is reliablebc's at its
  init, with 3.8 million.  At this limit a formula that doubles so takes
  the solver about 1.5 GB."
  8000000)

(defn- within-size?
  "Has formula f, written out, at most n nodes?  Stops counting there."
  [f n]
  (loop [open (list f), k 0]
    (cond
      (empty? open) true
      (= k n) false
      :else (let [x (first open)]
              (recur (if (vector? x) (into (rest open) (rest x)) (rest open)) (inc k))))))

(defn- solve-formula
  "The solver's answer on formula, within opts' budget, or nil where it
  has none: the formula is not one it reads, or is too large."
  [opts formula decls]
  (when (within-size? formula max-formula-size)
    (try (solve/valid? formula decls {:budget (or (:sym-budget opts) budget)})
         (catch clojure.lang.ExceptionInfo _ nil))))

(defn- key-of
  "[key rest-of-ints]: the value of key type kt the integers ints begin with."
  [ints kt decoded-code]
  (let [kt (plain-type kt)]
    (cond
      (contains? '#{Int Nat} kt) [(first ints) (rest ints)]
      (contains? '#{Keyword String Char Symbol} kt)
      [(decoded-code (first ints) ('{Keyword :keyword String :string Char :char Symbol :symbol} kt)) (rest ints)]
      (and (seq? kt) (= 'Tuple (first kt)))
      (reduce (fn [[out more] t] (let [[x more] (key-of more t decoded-code)] [(conj out x) more]))
              [[] ints] (rest kt))
      :else [::none ints])))

(defn- holds?
  "Does formula g hold in the model?"
  [g model]
  (if (boolean? g) g (solve/eval-formula g model)))

(defn- decode-map
  "A map's value in the model: the entries present in it; a record's keys
  it does not name are none, which is one value it may take.  An entry
  whose value the model leaves open -- a list the formula never reads --
  is left out, for the caller to fill and check."
  [v model decoded-code st]
  (let [dec #(decode % model decoded-code st)
        es (for [[p k x] (:map v)
                 :when (holds? p model)]
             [(dec k) (dec x)])]
    (if (some #(= ::none (first %)) es)
      ::none
      (cond-> (into {} (remove #(= ::none (second %))) es)
        ;; a record's value the model gives other keys: one, a key no
        ;; record names, as the tester draws (writ.spec.gen/*other-keys*)
        (and (contains? v :none) (not (holds? (:none v) model))) (assoc :writ.spec/other 0)))))

(defn- decode-amap
  "A map of unknown size's value in the model: the keys the model's
  predicate holds of, with the values the model gives there, then the
  stores on top."
  [v model decoded-code st]
  (let [dec #(decode % model decoded-code st)
        int-at (fn [t] (if (integer? t) t (solve/eval-term t model)))
        {:keys [base kt vt stores]} (:amap v)
        has (get-in @st [:ufs [(:id base) [] :pred]])
        pre (mapv int-at (:args base))
        n (count pre)
        ks (for [[args in?] (:map (get model has))
                 :when (and in? (= pre (vec (take n args))))]
             (vec (drop n args)))
        base-map (into {} (for [ints ks
                                :let [[k] (key-of ints kt decoded-code)
                                      x (dec (template st base [:val] vt (into pre ints)))]
                                :when (and (not= ::none k) (not= ::none x))]
                            [k x]))]
    (reduce (fn [m [g k p w]]
              (if (or (= ::none m) (not (holds? g model)))
                m
                (let [kk (dec k)]
                  (cond (= ::none kk) ::none
                        (holds? p model)
                        (let [x (dec w)] (if (= ::none x) (dissoc m kk) (assoc m kk x)))
                        :else (dissoc m kk)))))
            base-map stores)))

(def ^:private max-decoded-length
  "The longest vector of unknown length a counterexample spells out."
  4096)

(defn- decode-seqv
  "A vector of unknown length's value in the model: its slice of the
  base, the elements the model gives there, then the elements conj'd
  after it; ::none when it is too long to spell out."
  [v model decoded-code st]
  (let [{:keys [base off len sfx et kind]} (:seqv v)
        int-at (fn [t] (if (integer? t) t (solve/eval-term t model)))
        o (int-at off) n (int-at len)]
    (if (or (not (integer? o)) (not (integer? n)) (neg? n) (< max-decoded-length n))
      ::none
      (let [xs (into (mapv #(decode (template st base [:el] et (conj (vec (:args base)) (+ o %)))
                                    model decoded-code st)
                           (range n))
                     (map #(decode % model decoded-code st) sfx))]
        (cond (some #{::none} xs) ::none
              (= :vector kind) xs
              :else (apply list xs))))))

(defn- decode-set
  "A set's value in the model, or ::none when it has no end there: of
  known elements, each one whose guard holds (a set of finitely many
  literals is a Boolean apiece); else the elements the model's predicate
  holds of."
  [v model decoded-code st]
  (let [{:keys [pred elem elems clj-set]} (:set v)
        {m :map d :default} (get model pred)]
    (cond
      (and clj-set elems (nil? pred))
      (let [xs (for [[g e] elems :when (holds? g model)] (decode e model decoded-code st))]
        (if (some #{::none} xs) ::none (set xs)))
      (or (nil? pred) d) ::none
      :else (set (for [[args in?] m :when in?]
                   (decode (rebuild elem args) model decoded-code st))))))

(defn- decode
  "The Clojure value symbolic value v takes in the solver's model, or
  ::none when it has none there (a throw, a set with no end).  st, the
  evaluation's state, makes the values a map of unknown size holds at the
  keys the model puts in it."
  [v model decoded-code st]
  (let [dec #(decode % model decoded-code st)
        int-at (fn [t] (if (integer? t) t (solve/eval-term t model)))]
    (cond
      (= :bottom v) ::none
      (:union v) (if-let [[_ x] (first (filter #(solve/eval-formula (first %) model) (:union v)))]
                   (dec x)
                   ::none)
      (contains? v :int) (int-at (:int v))
      (contains? v :bool) (holds? (:bool v) model)
      (contains? v :const) (decoded-code (int-at (:const v)) (:ctype v))
      (:nil v) nil
      (:vec v) (let [xs (mapv dec (:vec v))] (if (some #{::none} xs) ::none xs))
      (contains? v :map) (decode-map v model decoded-code st)
      (:amap v) (decode-amap v model decoded-code st)
      (:seqv v) (decode-seqv v model decoded-code st)
      (:set v) (decode-set v model decoded-code st)
      :else ::none)))

(defn- code-value
  "What constant code k of kind ctype stands for in a model, by-code giving
  the code's own literals.  One the model picked that no literal of the code
  is, is a value of its own kind apart from the others: one per code, k and
  -k apart, and none a literal of the code would be."
  [by-code k ctype]
  (let [tag (str "writ%" (if (neg? k) "n" "") (abs k))]
    (get by-code k (case ctype
                     :string tag
                     :symbol (symbol tag)
                     :char (char (+ 0x4E00 (mod k 0x5000)))
                     (keyword tag)))))

(defn- decode-env
  "The values of env's variables in the model, or nil where one has none:
  an element of a type the evaluation has no value for has none."
  [env model codes st]
  (let [by-code (into {} (map (fn [[c k]] [k c])) codes)
        values (try (into {} (for [[v sv] env] [v (decode sv model (partial code-value by-code) st)]))
                    (catch clojure.lang.ExceptionInfo e
                      (if (::outside (ex-data e)) nil (throw e))))]
    (when-not (some #{::none} (vals values))
      values)))

(defn counterexample
  "Values of the variables for which hyps hold and goal g does not, from
  the solver's counter-model, or nil."
  [opts hyps g]
  (when-let [{:keys [formula decls env codes st]} (formula (assoc opts :lenient true) hyps g)]
    (let [r (solve-formula opts formula decls)]
      (when (= :invalid (:result r))
        (decode-env env (:model r) codes st)))))

(def ^:private ^:dynamic *refuted*
  "An atom set when the solver finds a counter-model of a goal that is one: then no part
  of the goal holds either, and none is tried."
  nil)

(defn- prove-under
  [opts hyps g]
  (when-let [{:keys [formula decls used profile st]} (formula opts hyps g)]
    (let [r (solve-formula opts formula decls)]
      ;; a counter-model refutes the goal only where no quantified fact was left out:
      ;; one instantiated at some indices only can be met by a model no value is
      (when (and *refuted* (= :invalid (:result r))
                 (empty? (:quants @st)) (empty? (:prefixes @st))
                 (empty? (:pair-quants @st)) (empty? (:key-steps @st))
                 (not (:acc-fold @st)))
        (reset! *refuted* true))
      (record-profile! profile)
      (when (and *why* (not= :valid (:result r)))
        (swap! *why* conj (str "solver: " (:result r) " " (pr-str (select-keys r [:reason :model])))))
      (when (= :valid (:result r)) [(:certificate r) used (boolean (:acc-fold @st))]))))

(defn- and-form?
  "Is term h an (and a b), as it is read: (if a b false), or (if a b a)
  where and's local was put back in place?"
  [h]
  (and (= :if (head h)) (or (= [:lit false] (nth h 3)) (same-term? (nth h 1) (nth h 3)))))

(defn- or-form?
  "Is term g an (or a b), as it is read: (if a a b)?"
  [g]
  (and (= :if (head g)) (same-term? (nth g 1) (nth g 2))))

(defn- or-parts
  "The parts of goal g, an or of them: each one truthy makes g truthy (the or's value is
  its first truthy part)."
  [g]
  (if (or-form? g) (cons (nth g 1) (or-parts (nth g 3))) [g]))

(defn- guard?
  "Is hypothesis h a refinement's predicate of a law's variable, which
  opts :guards names?"
  [opts h]
  (and (= :app (head h)) (contains? (:guards opts #{}) (second h))))

(defn- without [hyps is]
  (let [is (set is)] (vec (keep-indexed (fn [i h] (when-not (contains? is i) h)) hyps))))

(defn prove
  "prove*, once per goal and hypotheses within one law's search: two
  strategies that run the same goal whole ask the solver once.  opts
  :sym-memo, an atom, holds the answers."
  [opts hyps g]
  (if-let [memo (:sym-memo opts)]
    (let [k [hyps g (:types opts) (:total opts) (:generalized? opts)]]
      (if-let [e (find @memo k)]
        (val e)
        (let [r (prove* opts hyps g)] (swap! memo assoc k r) r)))
    (prove* opts hyps g)))

(defn prove*
  "[certificate fns-it-unfolded] proving goal g holds under hyps, or nil.
  Without the refinements of the law's variables first: a rule over a
  whole library is costly to read and most laws do not need it, and a
  proof under fewer hypotheses holds under all of them.  The certificate
  names the hypotheses it was made without."
  [opts hyps g]
  (let [;; (and a b), read as (if a b false), is a and b apart
        conjuncts (fn conjuncts [h]
                    (if (and-form? h)
                      (concat (conjuncts (nth h 1)) (conjuncts (nth h 2)))
                      [h]))
        ;; split only to leave guards out; otherwise the hypotheses as
        ;; they are, which a certificate without :without-hyps is replayed under
        split (if (seq (:guards opts)) (vec (mapcat conjuncts hyps)) hyps)
        gs (vec (keep-indexed (fn [i h] (when (guard? opts h) i)) split))
        refuted (atom false)]
    (or (when (seq gs)
          (when-let [[c used acc-fold?] (prove-under opts (without split gs) g)]
            [(assoc c :without-hyps gs) used acc-fold?]))
        ;; a counter-model under all the hypotheses, not fewer, refutes the goal
        (binding [*refuted* refuted] (prove-under opts hyps g))
        ;; a goal the solver could not settle whole, in smaller parts, unless the
        ;; whole has a counter-model (then so has a part)
        (when-not @refuted (prove-parts opts hyps g)))))

(defn- beta
  "Term g, an application of a fn literal to as many arguments, with the arguments put
  in place of its parameters; else nil."
  [g]
  (when (and (= :ap (head g)) (vector? (second g)) (= :fn (head (second g))))
    (let [[_ [_ ps body] & args] g]
      (when (and (every? symbol? ps) (= (count ps) (count args)))
        (t/subst body (zipmap ps args))))))

(defn- split-body-and
  "If body is an (and a b), possibly inside a let-style fn application,
  return [body-with-a body-with-b]; else nil."
  [body]
  (cond
    (and-form? body) [(nth body 1) (nth body 2)]
    (and (= :ap (head body)) (vector? (second body)) (= :fn (head (second body))))
    (let [[_ [_ ps inner] & args] body]
      (when-let [[a b] (split-body-and inner)]
        [(into [:ap [:fn ps a]] args) (into [:ap [:fn ps b]] args)]))))

(defn- every-and-split
  "If g is (every? (fn [p] ... (and a b)) xs), return the two subgoals
  [(every? (fn [p] ... a) xs) (every? (fn [p] ... b) xs)]; else nil."
  [g]
  (when (and (= :call (head g)) (= 'every? (second g)) (= 4 (count g))
             (vector? (nth g 2)) (= :fn (head (nth g 2))))
    (let [[_ _ [_ ps body] xs] g]
      (when-let [[a b] (split-body-and body)]
        [[:call 'every? [:fn ps a] xs] [:call 'every? [:fn ps b] xs]]))))

(defn- unfold-split
  "If g is a non-recursive defn call whose unfolded body can be split,
  return [f unfolded]; else nil."
  [opts g]
  (when (= :app (head g))
    (let [[_ f & args] g
          d (get-in opts [:defs f])]
      (when (and d (not (:outside d)) (not (:recursive? d))
                 (= (count (:params d)) (count args))
                 (or (empty? (:vector-params d))
                     (rw/vector-params-ok? (rw/context opts) d args)))
        (let [u (t/subst (:body d) (zipmap (:params d) args))]
          (when (or (and-form? u) (or-form? u)
                    (and (= :if (head u)) (= [:lit true] (nth u 3)))
                    (beta u) (every-and-split u))
            [f u]))))))

(defn- splits
  "The ways goal g under hyps comes apart into smaller goals, each [hyps goal], whose
  holding all makes g hold where a throw is not asked about (a value that throws counts
  as truthy there): [{:split name :goals [[hyps goal] ...]}].

    (or a b)         a, or b;
    (or (and c x) b) x where c holds, and b where it does not;
    (and a b)        a and b, or a and b where a holds;
    (if c x true)    x where c holds;
    ((fn [p] b) a)   b with a for p: the two are one value where a is one, and where a
                     throws so does the application;
    (every? (fn [p] (and a b)) xs)  every? of a and every? of b;
    (f a ...)        unfolded body of non-recursive f when that body splits."
  [opts hyps g]
  (let [hyps (vec hyps)]
    (cond
      (or-form? g)
      (concat (map-indexed (fn [i p] {:split [:disjunct i] :goals [[hyps p]]}) (or-parts g))
              (when (and-form? (nth g 1))
                (let [[_ c x] (nth g 1)]
                  [{:split [:cases] :goals [[(conj hyps c) x] [(conj hyps [:call 'not c]) (nth g 3)]]}])))
      (and-form? g)
      [{:split [:apart] :goals [[hyps (nth g 1)] [hyps (nth g 2)]]}
       {:split [:under] :goals [[hyps (nth g 1)] [(conj hyps (nth g 1)) (nth g 2)]]}]
      (and (= :if (head g)) (= [:lit true] (nth g 3)))
      [{:split [:implies] :goals [[(conj hyps (nth g 1)) (nth g 2)]]}]
      (beta g)
      [{:split [:beta] :goals [[hyps (beta g)]]}]
      (every-and-split g)
      (let [[g1 g2] (every-and-split g)]
        [{:split [:every-and] :goals [[hyps g1] [hyps g2]]}])
      (unfold-split opts g)
      (let [[f u] (unfold-split opts g)]
        (for [s (splits opts hyps u)]
          (assoc s :split [:unfold f (:split s)] :used (conj (or (:used s) #{}) f)))))))

(defn- prove-split
  "[certificate used acc-fold?] proving each goal of split s, or nil."
  [opts {:keys [split goals used]}]
  (loop [gs goals, cs [], acc (or used #{}), acc-fold? false]
    (if-let [[h g] (first gs)]
      (when-let [[c u af?] (prove opts h g)]
        (recur (rest gs) (conj cs c) (into acc u) (or acc-fold? af?)))
      [{:split split :parts cs} acc acc-fold?])))

(defn- prove-parts
  "Goal g proved in parts (splits), each a smaller formula, as [certificate used] or nil;
  not under :total, where a throw is asked about."
  [opts hyps g]
  (when-not (:total opts)
    (some #(prove-split opts %) (splits opts hyps g))))

(defn verify
  "Does certificate c prove goal g under hyps (less the ones it names as
  made without)?  One made of parts proves each goal of the split it names."
  [opts hyps g c]
  (if-let [k (:split c)]
    (let [s (first (filter #(= k (:split %)) (splits opts hyps g)))
          ok (boolean (and (not (:total opts)) s (= (count (:goals s)) (count (:parts c)))
                           (every? identity (map (fn [[h g'] p] (verify opts h g' p)) (:goals s) (:parts c)))))]
      (when (and ok (:unfolded opts) (seq (:used s)))
        (swap! (:unfolded opts) into (:used s)))
      ok)
    (verify-whole opts hyps g c)))

(defn- verify-whole
  [opts hyps g c]
  (if-let [{:keys [formula decls used]}
           (formula opts (if-let [w (:without-hyps c)]
                           (without (vec (mapcat (fn conjuncts [h]
                                                   (if (and-form? h)
                                                     (concat (conjuncts (nth h 1)) (conjuncts (nth h 2)))
                                                     [h]))
                                                 hyps))
                                    w)
                           hyps)
                    g)]
    (let [ok (try (solve/verify formula decls c)
                  (catch clojure.lang.ExceptionInfo _ false))]
      ;; what a replay unfolds is what the proof reads of the code
      (when (and ok (:unfolded opts)) (swap! (:unfolded opts) into used))
      ok)
    false))
