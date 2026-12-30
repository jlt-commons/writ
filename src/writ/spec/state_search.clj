(ns writ.spec.state-search
  "The breadth-first search of every state a behaviour spec's runs reach (writ.spec.env-run
  /search calls it): explicit-state, untrusted, as proof search is.  A node is [step value
  monitor], the monitor a pattern's state (nil without one); a move is {:ps [position ..]
  :to [step value] | nil}.

  Over #103's search it adds what a model checker needs, translated from Veil's concrete
  model checker (Apache-2.0, Veil/Core/Tools/ModelChecker/Interface.lean and
  Concrete/Core.lean, by way of quint's `--state-constraints` and `--max-steps`):

    :starts       several initial states, Veil's initStates (else :entry and :x)
    :constraint   (fn [step value]) a state constraint: a state it is false of is neither
                  explored nor kept, nor are its successors (Veil's
                  restrictSystemByStateConstraints; quint's --state-constraints)
    :max-steps    the depth bound (Veil's reachedDepthBound, quint's --max-steps): a state
                  that many moves from a start is kept but not expanded; when one of them
                  has a successor not seen, the search says so (:bounded)
    :key          (fn [value]) the key a value is told apart by (default the value): two
                  states are one when their steps, keys and monitors are equal
    :graph?       keep the graph: every node, its depth, and the moves between them
    :label        (fn [positions]) a move's label: :stats :generated counts the successors
                  each label generated (Veil's actionStats statesGenerated)

  The result's :stats are Veil's metrics: :distinct-states, :states-found (the successors
  generated, before deduplication; Veil's statesFound), :diameter (the completed depth),
  :constrained (successors a constraint dropped).")

(def max-heartbeats
  "The work a law's searches may do together (with-budget), or one search on its own, in
  heartbeats, as writ.lean.config counts a kernel check's: one per state explored, per move
  taken from it and per event guard tried (writ.spec.env-run/enabled), so a search an event
  over a large parameter set makes wide is cut short at the same place on every machine.  A
  search past it is :open, never :holds, and a law falls back to sampled runs as it does
  past max-states.  ewd840's ring of 9 nodes spends about 2.5 million on its 20000 states."
  2000000)

(def timeout-ms
  "The wall-clock safety stop of a law's searches, or one search's, in milliseconds: it
  stops what the heartbeats do not count (a slow guard).  Unlike the heartbeats, where it
  stops depends on the machine."
  120000)

(def ^:dynamic *budget*
  "While a law's trials run (with-budget), what its searches share: {:left (a volatile of
  the heartbeats left) :max n :deadline (a System/nanoTime) :ms n}; nil, each search has its
  own."
  nil)

(def ^:dynamic *walk-budget*
  "While a law's trials run (with-budget), what its sampled runs share (spending), in
  *budget*'s shape: a budget of their own, the same size as the searches', so a law whose
  searches spent theirs still has runs to sample.  nil, sampled runs are not counted."
  nil)

(def ^:private ^:dynamic *beats*
  "The budget of the search running, *budget*'s shape with :n, its heartbeats counted to
  space out reading the clock; nil outside a search."
  nil)

(defn budget
  "A budget of opts' :max-heartbeats (default max-heartbeats) and :timeout-ms (default
  timeout-ms), from now."
  [opts]
  (let [n (long (or (:max-heartbeats opts) max-heartbeats))
        ms (long (or (:timeout-ms opts) timeout-ms))]
    {:left (volatile! n) :max n :ms ms :deadline (+ (System/nanoTime) (* 1000000 ms)) :n (volatile! 0)}))

;; what runs sampled outside a law's trials and a check count by
(def ^:private process-samples {:seed 0 :drawn (atom 0)})

(def ^:dynamic *samples*
  "What the runs sampled now draw their seeds from (sample-seed): {:seed :drawn}, :drawn an
  atom of how many were sampled so far.  A law's trials have their own (with-samples)."
  process-samples)

(defn with-samples
  "f called with the runs it samples drawn from seed, counted from none: the same runs
  whatever was sampled before, by another law or another spec."
  [seed f]
  (binding [*samples* {:seed (or seed 0) :drawn (atom 0)}] (f)))

(defn sample-seed
  "A seed for a sampled run from x: *samples*' seed, x, and how many runs were sampled
  before it, so the same input sampled again runs other choices."
  [x]
  (let [{:keys [seed drawn]} *samples*]
    (bit-and (hash [seed x (swap! drawn inc)]) 0x7fffffff)))

(defn with-budget
  "f called with one budget, of opts (a law's :search options, or nil for the defaults), for
  every search it makes, and one more of the same size for every sampled run (spending)."
  [opts f]
  (binding [*budget* (budget opts) *walk-budget* (budget opts)] (f)))

(defn- stopped [limit {:keys [max ms]}]
  (ex-info (if (= :heartbeats limit)
             (str "its work budget of " max " heartbeats ran out (:search {:max-heartbeats n} raises it)")
             (str "its time limit of " ms " ms ran out (:search {:timeout-ms n} raises it)"))
           {::budget limit}))

(defn spend!
  "Spend n heartbeats of the running search's budget, throwing once it is spent or its
  deadline has passed; outside a search, nothing."
  ([] (spend! 1))
  ([n]
   (when-let [{:keys [left deadline] c :n :as b} *beats*]
     (when (neg? (vswap! left - n))
       (throw (stopped :heartbeats b)))
     (let [before @c after (vswap! c + n)]
       ;; the clock read once in 1024 heartbeats
       (when (and (not= (bit-shift-right before 10) (bit-shift-right after 10))
                  (> (System/nanoTime) deadline))
         (throw (stopped :wall-clock b)))))))

(defn spending
  "f called with the sampled runs' budget of the law running (with-budget, *walk-budget*)
  spent by spend!: a law's sampled runs, which it takes once a search could not finish,
  spend one heartbeat a move and one a guard tried, as a search does.  Outside a law, or
  inside a search, f as it is."
  [f]
  (if (and *walk-budget* (nil? *beats*))
    (binding [*beats* (assoc *walk-budget* :n (volatile! 0))] (f))
    (f)))

(def search-cut-off-note
  "What a law's message says when a search of a graph's states could not finish
  (writ.spec.liveness), or the runs sampled in its place, by which it is told apart."
  "could not finish its search")

(defn budget-spent?
  "While a law's trials run (with-budget): has its searches' budget or its sampled runs'
  run out, so that every later search or run of the law stops whatever its input?"
  []
  (boolean (some (fn [b] (and b (or (neg? @(:left b)) (> (System/nanoTime) (:deadline b)))))
                 [*budget* *walk-budget*])))

(defn budget-stop?
  "Is ex a search's or a sampled run's stop at the end of its budget (spend!)?"
  [ex]
  (boolean (::budget (ex-data ex))))

(defn exact-key
  "x as a key that two values share only when code cannot tell them apart: = takes a
  vector, a list and a seq of the same elements to be one value, a sorted map to be a hash
  map of its entries, 1 to be 1N, and -0.0 to be 0.0, and code may tell each pair apart
  (`conj`, `sorted?`, `class`, `str`); and takes a NaN to be unequal to itself, so a value
  holding one is never found again.  Here a NaN is the same as a NaN, the rest kept apart.
  Each kind is tagged with a vector a vector's own key never is, so no two kinds share a
  key.  A cache of searches by their start keys by it (writ.spec.behaviour-run,
  writ.spec.liveness), as a search keys its states (node-key)."
  [x]
  (cond (instance? Long x) x
        (double? x) [::double (str x)]
        (number? x) [::number (str (class x)) (str x)]
        (record? x) [::record (str (type x)) (exact-key (into {} x))]
        (map-entry? x) [::entry (exact-key (key x)) (exact-key (val x))]
        (map? x) (if (sorted? x)
                   [::sorted-map (mapv (fn [[k v]] [(exact-key k) (exact-key v)]) x)]
                   (into {} (map (fn [[k v]] [(exact-key k) (exact-key v)])) x))
        (set? x) (if (sorted? x) [::sorted-set (mapv exact-key x)] (into #{} (map exact-key) x))
        (vector? x) [::vector (mapv exact-key x)]
        (seq? x) [(if (list? x) ::list ::seq) (mapv exact-key x)]
        :else x))

(defn- nan? [x] (and (number? x) (not= x x)))

(defn- holds-nan? [x] (boolean (some nan? (tree-seq coll? seq x))))

(defn- nan-free*
  "x with each NaN in it ::nan, the parts that hold none the same objects."
  [x]
  (letfn [(same? [xs ys] (every? true? (map identical? xs ys)))]
    (cond (double? x) (if (not= x x) ::nan x)
          (map? x) (if (same? (keys x) (map nan-free* (keys x)))
                     (reduce-kv (fn [m k v] (let [v2 (nan-free* v)] (if (identical? v v2) m (assoc m k v2)))) x x)
                     (into {} (map (fn [[k v]] [(nan-free* k) (nan-free* v)])) x))
          (vector? x) (reduce-kv (fn [acc i v] (let [v2 (nan-free* v)] (if (identical? v v2) acc (assoc acc i v2)))) x x)
          (set? x) (let [ys (mapv nan-free* x)] (if (same? x ys) x (set ys)))
          (seq? x) (let [ys (mapv nan-free* x)] (if (same? x ys) x (apply list ys)))
          :else x)))

(defn nan-free
  "x with each NaN in it, at any depth, ::nan: a NaN is not = to itself, so a state that
  holds one, rebuilt by a step, would never be the state already seen, and a search would
  run on to its budget.  x itself when it holds none.  One pass that rebuilds only what
  holds a NaN: a search from a start holding one keys every state so, and a walk of the
  whole state each time took lock's search five times as long."
  [x]
  (nan-free* x))

(declare exact=)

(defn- exact-items=
  "Are seqs xs and ys of one length, their items exact= in turn?"
  [xs ys]
  (loop [a (seq xs) b (seq ys)]
    (cond (and (nil? a) (nil? b)) true
          (or (nil? a) (nil? b)) false
          (exact= (first a) (first b)) (recur (next a) (next b))
          :else false)))

(defn- exact-number= [x y]
  (cond (instance? Long x) (and (instance? Long y) (= x y))
        (double? x) (and (double? y) (= (str x) (str y)))
        :else (and (number? y) (= (class x) (class y)) (= x y))))

(defn- exact-map=
  "Hash maps x and y: each entry of x is in y, its key and value exact= to y's."
  [x y]
  (and (= (count x) (count y))
       (reduce-kv (fn [_ k v] (let [e (find y k)]
                                (if (and e (exact= k (key e)) (exact= v (val e))) true (reduced false))))
                  true x)))

(defn- exact-set=
  "Hash sets x and y: each item of x is in y, exact= to y's."
  [x y]
  (and (= (count x) (count y))
       (every? (fn [e] (let [e' (get y e ::none)] (and (not= ::none e') (exact= e e')))) x)))

(defn- exact-map-kind=
  "Maps (a record, sorted or hash) x and y."
  [x y]
  (cond (record? x) (and (record? y) (= (type x) (type y)) (exact-map= (into {} x) (into {} y)))
        (record? y) false
        (sorted? x) (and (sorted? y) (exact-items= (mapcat identity x) (mapcat identity y)))
        :else (and (not (sorted? y)) (exact-map= x y))))

(defn- exact-coll= [x y]
  (cond (map-entry? x) (and (map-entry? y) (exact-items= x y))
        (map? x) (and (map? y) (exact-map-kind= x y))
        (set? x) (and (set? y) (= (sorted? x) (sorted? y))
                      (if (sorted? x) (exact-items= x y) (exact-set= x y)))
        (vector? x) (and (vector? y) (not (map-entry? y)) (= (count x) (count y)) (exact-items= x y))
        :else (and (seq? y) (= (list? x) (list? y)) (exact-items= x y))))

(defn exact=
  "Can no code tell x and y apart?  = without what = merges: a vector and a list or seq,
  a list and another seq, a sorted collection and a hash one, a record and a map, -0.0
  and 0.0, 1 and 1N.  A part both share is the same at once, so two states built from one
  are compared only where they differ."
  [x y]
  (or (identical? x y)
      (cond (number? x) (exact-number= x y)
            (or (coll? x) (seq? x)) (exact-coll= x y)
            :else (and (= x y) (= (class x) (class y))))))

(defrecord ^:private Exact [k])

(defn- node-key
  "The key node [s v st] is told apart by when no node seen so far is = to it."
  [key [s v st]]
  [s (key v) st])

(defn- resolved
  "[k found'] for node n: its key among the nodes (by key) seen and found this step
  (found, by =-key), = and exact= to the one of them it meets, else n's own.  States are
  met by =, then checked: = takes a list for the vector seen first, and a search never
  explored it, so it could say a law holds that a step from the list breaks
  (writ-c7d.128).  A state = to one seen but told apart from it is keyed by its exact-key,
  in a record no value of a spec is.  A state seen for the first time costs no more than
  it did; one seen again, one comparison more.  The key of a state seen is the one it was
  stored under, not k: a graph's moves and successors then refer to the state's one key,
  not each to a copy of it (writ-c7d.167)."
  [key nodes found [s v st :as n]]
  (let [k (node-key key n)]
    (if-let [e (or (find nodes k) (find found k))]
      (let [[_ v' st'] (val e)]
        (if (and (exact= (key v) (key v')) (= st st'))
          [(clojure.core/key e) found]
          [[s (->Exact (exact-key (key v))) st] found]))
      [k (assoc found k n)])))

(defn key-in
  "The key of node [s v st] in a search's graph g (its :nodes), key the search's :key:
  the key a search gave it, if it reached it."
  [g key n]
  (first (resolved key (:nodes g) {} n)))

(defn path-to
  "The positions of the run to the node keyed k, from parents ({k [prev-k ps]}): the start's
  positions, then each move's."
  [parents k start-ps]
  (loop [n k acc ()]
    (let [[prev ps] (get parents n)]
      (if prev
        (recur prev (concat ps acc))
        (vec (concat (get start-ps n) acc))))))

(defn- adv
  "Monitor st after position pos, as ctx's :advance makes it."
  [{:keys [advance]} st pos]
  (if advance (advance st pos) st))

(defn- pending-loop
  "A loop of node keys, each one whose open window counts if the run stays there forever
  (leads-to, once): what is left of the pending nodes once those with no pending successor
  are taken away, again and again, is a loop or leads to one."
  [{:keys [pending?]} succs ks]
  (let [pend (set (filter (fn [k] (pending? (nth k 2))) ks))
        core (loop [s pend]
               (let [s' (set (filter (fn [n] (some s (keys (get succs n)))) s))]
                 (if (= s' s) s (recur s'))))]
    (when (seq core)
      (loop [n (first (sort-by pr-str core)), seen []]
        (if-let [i (first (keep-indexed (fn [i m] (when (= m n) i)) seen))]
          (subvec seen i)
          (recur (first (sort-by pr-str (filter core (keys (get succs n))))) (conj seen n)))))))

(defn- stats [{:keys [parents found constrained depth-done generated]}]
  (cond-> {:distinct-states (count parents) :states-found found :diameter depth-done :constrained constrained}
    generated (assoc :generated generated)))

(defn- violated
  "The violation of a search at node key k, ps the positions past it."
  [{:keys [start-ps]} {:keys [parents]} k ps]
  {:verdict :violated :positions (into (path-to parents k start-ps) ps)})

(defn- verdict-at
  "The search's verdict at node [s v st] (key k), whose moves are ms, before any move from it:
  found, deadlocked, a run that ends badly; else nil."
  [{:keys [goal wait? p end-bad?] :as ctx} sch k [s v st] ms]
  (cond
    (and goal (not= :stuck ms) (goal s v ms))
    {:verdict :found :positions (path-to (:parents sch) k (:start-ps ctx)) :key k}
    (= :stuck ms) nil
    (and (empty? ms) (wait? s) (not p) (not goal) (not (:graph? ctx)))
    (assoc (violated ctx sch k []) :deadlock s)
    (and (empty? ms) p (end-bad? st))
    (assoc (violated ctx sch k []) :deadlock (when (wait? s) s))))

(defn- bad-move
  "The positions of the first of steps ([ps to st']) that breaks the pattern, a move that
  stays bad or ends the run with it bad."
  [{:keys [p bad? end-bad?]} steps]
  (when p
    (first (for [[ps to st'] steps
                 :when (if to (bad? st') (end-bad? st'))]
             ps))))

(defn- kept?
  "Does the state a move reaches pass the state constraint?"
  [{:keys [constraint]} [s v]]
  (or (nil? constraint) (boolean (constraint s v))))

(defn- counted
  "Search state sch with node k's successors nodes counted ([node positions] each), kept of
  them the ones the constraint keeps: Veil's statesFound, per-label statesGenerated, and the
  constrained ones."
  [ctx sch k nodes kept]
  (cond-> (-> sch
              (update :found + (count nodes))
              (update :constrained + (- (count nodes) (count kept)))
              (update :todo pop))
    (:label ctx) (update :generated #(reduce (fn [m [_ ps]] (update m ((:label ctx) ps) (fnil inc 0))) % nodes))
    ;; a state whose every successor the constraint left out is not deadlocked
    (and (:graph? ctx) (seq nodes) (empty? kept)) (update :cut (fnil conj #{}) k)))

(defn- enqueued
  "Search state sch with the nodes fresh ([key node] each) first reached from node k at
  depth d by positions via, queued; past :max-steps, only noted as cut off."
  [sch {:keys [max-steps] :as ctx} k d fresh via]
  (if (and max-steps (>= d max-steps))
    (cond-> sch (seq fresh) (assoc :bounded true))
    (-> (do (when-let [f (:stored ctx)] (doseq [[_ n] fresh] (f n))) sch)
        (update :todo into (map first fresh))
        (update :parents into (for [[nk] fresh] [nk [k (get via nk)]]))
        (update :depth into (for [[nk] fresh] [nk (inc d)]))
        (update :nodes into fresh))))

(defn- keyed-moves
  "Moves ms as a graph with :keyed-moves? keeps them: each {:ps positions :key k}, k the key
  of the state it reached, nil for one that ends the run or the constraint left out.
  reached, per move [node positions kept?] or nil; ks, the keys of the kept ones in turn."
  [ms reached ks]
  (first (reduce (fn [[acc ks] [{:keys [ps]} [_ _ k?]]]
                   (if k?
                     [(conj acc {:ps ps :key (first ks)}) (rest ks)]
                     [(conj acc {:ps ps :key nil}) ks]))
                 [[] ks] (map vector ms reached))))

(defn- expanded
  "Search state sch after node (key k, depth d)'s moves ms are taken, or {:result r} for a
  violation."
  [{:keys [key keyed-moves?] :as ctx} sch k [_ _ st] ms]
  (let [d (get-in sch [:depth k])
        steps (for [{:keys [ps to]} ms] [ps to (reduce #(adv ctx %1 %2) st ps)])]
    (if-let [bad (bad-move ctx steps)]
      {:result (violated ctx sch k bad)}
      (let [;; per move, [node positions kept?], nil for one that ends the run
            reached (mapv (fn [[ps to st']] (when to (let [n (conj (vec to) st')] [n ps (kept? ctx n)]))) steps)
            nodes (for [[n ps] reached :when n] [n ps])
            kept (for [[n ps k?] reached :when k?] [n ps])
            ;; [key node move] of each, keyed as found here and before
            keyed (first (reduce (fn [[acc found] [n ps]]
                                   (let [[nk found] (resolved key (:nodes sch) found n)]
                                     [(conj acc [nk n ps]) found]))
                                 [[] {}] kept))
            ;; the first move to reach each node, as `fresh` keeps it
            via (reduce (fn [m [nk _ ps]] (if (contains? m nk) m (assoc m nk ps))) {} keyed)
            ;; [key node] of each node first reached here, once each, in the order of the
            ;; moves: an array map turns into a hash map past 8 entries, which queued them
            ;; in its keys' hash order, so which shortest run was found hung on the hashes
            fresh (first (reduce (fn [[acc ks] [nk n]]
                                   (if (or (contains? ks nk) (contains? (:parents sch) nk))
                                     [acc ks]
                                     [(conj acc [nk n]) (conj ks nk)]))
                                 [[] #{}] keyed))]
        (cond-> (-> (counted ctx sch k nodes kept)
                    (enqueued ctx k d fresh via)
                    (update :depth-done max d))
          ;; a keyed graph's successors are its moves' keys
          keyed-moves? (assoc-in [:moves k] (keyed-moves ms reached (map first keyed)))
          (not keyed-moves?) (assoc-in [:succs k] via))))))

(defn- searched-all
  "The verdict once every state is seen: a loop that keeps leads-to or once waiting violates
  it, else it holds."
  [{:keys [p start-ps] :as ctx} {:keys [parents succs]}]
  (if-let [cyc (and p (contains? #{:leads-to :once} (:kind p))
                    (pending-loop ctx succs (keys parents)))]
    (let [pre (path-to parents (first cyc) start-ps)
          loop-ps (vec (mapcat (fn [[a b]] (get-in succs [a b]))
                               (partition 2 1 (conj cyc (first cyc)))))]
      ;; the run: to the loop's first state, then round it forever
      {:verdict :violated :positions (into pre loop-ps) :loop (count pre)})
    {:verdict :holds}))

(defn- finish
  "Result r of a search in state sch, with its stats and, asked for, its graph.  :states
  counts the states [step value] apart from the monitor's."
  [{:keys [graph? start-ps]} sch r]
  (cond-> (assoc r :states (count (distinct (map #(subvec % 0 2) (keys (:parents sch))))) :stats (stats sch))
    (:bounded sch) (assoc :bounded true)
    graph? (assoc :graph (assoc (select-keys sch [:nodes :parents :succs :depth :stuck :cut :order :moves]) :start-ps start-ps))))

(defn- seen
  "Search state sch with node k explored, its moves ms: kept in order, and ms with them,
  when ctx asks for :all-moves?."
  [sch {:keys [all-moves?]} k ms]
  (cond-> sch
    all-moves? (-> (update :order (fnil conj []) k)
                   (assoc-in [:moves k] ms))))

(defn- explore
  "Search from search state sch to the end.  ctx's :at, a volatile, holds the search state
  each state is explored from, for a search a move or its budget stops."
  [{:keys [moves cap at] :as ctx} sch]
  (loop [sch sch]
    (vreset! at sch)
    (if-let [k (peek (:todo sch))]
      (let [[s v :as node] (get (:nodes sch) k)
            _ (spend!)
            ms (moves s v)
            _ (when (sequential? ms) (spend! (count ms)))]
        (if (> (count (:parents sch)) cap)
          (finish ctx sch {:verdict :open :why (str "more than " cap " states") :cap cap})
          (if-let [r (verdict-at ctx sch k node ms)]
            (finish ctx sch r)
            (if (= :stuck ms)
              (recur (-> sch (update :todo pop) (update :stuck (fnil conj []) k) (seen ctx k ms)))
              (let [nxt (expanded ctx (seen sch ctx k ms) k node ms)]
                (if (:result nxt) (finish ctx sch (:result nxt)) (recur nxt)))))))
      (finish ctx sch (searched-all ctx sch)))))

(def max-states
  "The most states a search explores before it gives up."
  20000)

(defn search
  "Every state a run reaches, breadth first.  opts: :moves (fn [step x] [{:ps [position ..]
  :to [step x'] | nil}] or :stuck), :wait? (fn [step]), :entry and :x or :starts [[step x]
  ..], and the monitor of a pattern, if any: :p, :init-st, :advance (fn [st position]),
  :bad? and :end-bad? (fns of a monitor state), :pending? (a state whose open window a loop
  keeps open); :goal, :constraint, :max-steps, :max-states, :key and :graph? (see the
  namespace doc); :start-position (fn [step x]), the position a start is entered at
  (default {:kind :step :step step :v x}); :stored (fn [node]), called on each node as the
  search first stores it.  Returns

    {:verdict :holds}
    {:verdict :violated :positions [..] :loop i? :deadlock s?}
    {:verdict :found :positions [..] :key k}  the first state :goal holds of
    {:verdict :open :why msg}                 past :max-states, or a move it cannot take

  each with :states, :stats and, past :max-steps, :bounded; with :graph?, :graph {:nodes
  {k node} :parents {k [prev-k positions]} :succs {k {k' positions}} :depth {k d} :stuck
  [k] :cut #{k} :start-ps {k positions}}, :cut the nodes whose every successor the
  constraint left out; with :all-moves? too, :order [k ..], the nodes explored in turn,
  and :moves {k moves}, each one's moves as :moves gave them.  With :keyed-moves? as well
  (for a search without a pattern), each of a node's moves is kept as {:ps positions :key
  k'}, k' the key of the node it reached (nil for none the graph keeps), and :succs is not
  kept: a node's successors are its moves' keys.  With :graph? a wait step where nothing is enabled is kept, not
  reported: the caller reads deadlocks off the graph."
  [{:keys [entry x starts init-st bad?] :as opts}]
  (let [starts (or starts [[entry x]])
        ;; a start that holds a NaN keys its states nan-free, a NaN the same as a NaN; the
        ;; walk costs a search of NaN-free states nothing
        key (cond->> (or (:key opts) identity)
              (some (comp holds-nan? second) starts) (comp nan-free))
        ctx (assoc opts :key key :cap (or (:max-states opts) max-states))
        roots (for [[s x] starts
                    :let [ps [(if-let [f (:start-position opts)] (f s x) {:kind :step :step s :v x})]
                          st (reduce #(adv ctx %1 %2) init-st ps)]]
                [[s x st] ps])
        kept (filter #(kept? ctx (first %)) roots)
        ks (first (reduce (fn [[acc found] [n]] (let [[k found] (resolved key {} found n)] [(conj acc k) found])) [[] {}] kept))
        _ (when-let [f (:stored opts)] (doseq [[n] kept] (f n)))
        sch {:todo (into clojure.lang.PersistentQueue/EMPTY (distinct ks))
             :parents (into {} (for [k ks] [k nil]))
             :nodes (into {} (map (fn [k [n]] [k n]) ks kept))
             :depth (into {} (for [k ks] [k 0]))
             :succs {} :found (count roots) :generated (when (:label opts) {}) :constrained (- (count roots) (count kept)) :depth-done 0}
        ctx (assoc ctx :start-ps (into {} (map (fn [k [_ ps]] [k ps]) ks kept)) :at (volatile! sch))]
    (if-let [[k] (first (filter (fn [[_ [[_ _ st]]]] (and bad? (bad? st))) (map vector ks kept)))]
      (finish ctx sch {:verdict :violated :positions (get (:start-ps ctx) k)})
      (try
        ;; where the search had got to, for a result it stops short of the end
        (binding [*beats* (if (or (:max-heartbeats opts) (:timeout-ms opts) (nil? *budget*))
                            (budget opts)
                            (assoc *budget* :n (volatile! 0)))]
          (explore ctx sch))
        (catch clojure.lang.ExceptionInfo ex
          (cond
            (:writ.spec.env-run/open (ex-data ex)) (finish ctx @(:at ctx) {:verdict :open :why (ex-message ex)})
            ;; cut short by its budget: open, which decides nothing, and says which limit
            (::budget (ex-data ex)) (finish ctx @(:at ctx) {:verdict :open :why (ex-message ex) :limit (::budget (ex-data ex))})
            :else (throw ex)))))))
