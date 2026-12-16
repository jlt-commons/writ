(ns writ.spec.model-search
  "The state graph of a behaviour spec: every state its runs reach from its initial states,
  found by the breadth-first search of writ.spec.state-search, the steps' code run as it is
  and every event of its `on` forms taken with every value of its parameters.  Untrusted,
  as proof search is: what it finds a model checker certifies (writ.spec.model-check).

  A state is where a run is: a step it enters, or an outcome in :out it ended in, with the
  value there and the spec's vars.  `explore` is the API a temporal check builds on:

    (explore 'my.spec-ns {:inputs [..] :constraint f :max-steps n :max-states n})
    => {:states      [{:id 0 :step s :value v :vars {:cash 0} :depth 0} ..]  ids in BFS order
        :init        [id ..]                     the initial states
        :edges       [{:from id :to id :label l} ..]
                     l {:step s :outcome o} for a step's code, {:step s :event e :with p}
                     for an event, :env true
        :deadlocks   [id ..]  wait steps where no event is enabled
        :stuck       [id ..]  steps whose result is in none of their outcomes
        :termination {:kind :explored-all-reachable-states}
                     {:kind :reached-depth-bound :depth n}
                     {:kind :max-states :max n}
                     {:kind :found :id id}        :goal held there
                     {:kind :open :why msg}       a move the search cannot take
        :constrained n                            successors the state constraint left out
        :stats       Veil's metrics, and :action-stats per label
        :path        (fn [id] [position ..])      the shortest run to a state
        :chain       (fn [id] [id ..])            the states along it, from an initial one
        :moves       [[{:to id :ps [position ..]} ..] | :stuck | nil ..]
                     per state, every move from it in the order the search took them,
                     several to one state apart (an :edges entry is one per pair); nil
                     for a state not explored
        :code        {sym value} the target's vars as the search ran its code
        :vars        [sym ..]}

  quint's simulator (evaluator/src/simulator.rs, Apache-2.0, Copyright 2022 Informal
  Systems) starts from `init` and takes `step` up to --max-steps times; here the initial
  states are the first step entered on each input (`:inputs`, else every value of a finite
  :in), with the vars as the target's source gives them, and a move is any action enabled:
  the step's code or an event.  Veil's state constraints and depth bound are
  writ.spec.state-search's.  New, with no quint counterpart: a state carries the vars, set
  before the step's code runs and read after it, and states are told apart by `state-key`,
  which keeps what Clojure's = forgets (a vector from a list, 1 from 1.0, a sorted map from
  a hash map) but not the iteration order of an unsorted map or set."
  (:require [writ.spec.behaviour-induction :as ind]
            [writ.spec.behaviour-route :refer [entry-type]]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.env-run :as env-run]
            [writ.spec.state-search :as ss]
            [writ.spec.surface :refer [registry]]
            [writ.spec.vars :as vars]))

;; --- telling states apart --------------------------------------------------------------------

(defn- key-rank
  "Where a key's kind sorts among the others, so keys of mixed kinds have one order."
  [k]
  (cond (nil? k) 0 (boolean? k) 1 (number? k) 2 (char? k) 3 (string? k) 4
        (keyword? k) 5 (symbol? k) 6 (vector? k) 7 :else 8))

(defn- key-compare
  "A total order on state keys: by kind, then by value, a vector item by item."
  [a b]
  (let [ra (key-rank a) rb (key-rank b)]
    (cond
      (not= ra rb) (compare ra rb)
      (= 7 ra) (loop [i 0]
                 (cond (= i (count a)) (compare (count a) (count b))
                       (= i (count b)) 1
                       :else (let [c (key-compare (nth a i) (nth b i))]
                               (if (zero? c) (recur (inc i)) c))))
      (= 8 ra) (let [c (compare (str (type a)) (str (type b)))]
                 (if (zero? c) (compare (pr-str a) (pr-str b)) c))
      :else (compare a b))))

(defn- in-key-order
  "Keys xs of a collection's items, sorted: the collection's order is not part of the key."
  [xs]
  (vec (sort key-compare xs)))

(defn state-key
  "A key of value x that tells apart what Clojure's = merges and code could see: each
  collection tagged with its kind (vector, list or seq, map, sorted map, set, sorted set,
  record type), each number with its class.  A vector's, a seq's and a sorted collection's
  items are kept in their order; an unsorted map's or set's are not, as their iteration
  order is not the value's: two = maps are one state whatever order they iterate in.  Jolt
  can even give one map literal back in another order later in a run (writ-r5m)."
  [x]
  (let [entries (fn [m] (mapv (fn [[k v]] [(state-key k) (state-key v)]) m))]
    (cond
      (record? x) [:record (str (type x)) (in-key-order (entries x))]
      (map? x) (if (sorted? x) [:sorted-map (entries x)] [:map (in-key-order (entries x))])
      (set? x) (if (sorted? x) [:sorted-set (mapv state-key x)] [:set (in-key-order (map state-key x))])
      (vector? x) [:vector (mapv state-key x)]
      (seq? x) [:seq (mapv state-key x)]
      ;; a long, the common number, stands for itself; another number is tagged with its
      ;; class, so 1 and 1.0 stay apart
      (instance? Long x) x
      (number? x) [(str (class x)) x]
      :else x)))

;; --- the initial states ----------------------------------------------------------------------

(def max-inputs
  "The most values of a finite :in the search starts from."
  1000)

(defn- refinement [e t]
  (some #(when (= t (:name %)) %) (:refines e)))

(defn- cross
  "Every vector of one item from each of xss, or nil when one of them is nil."
  [xss]
  (when (every? some? xss) (reduce (fn [acc xs] (for [a acc x xs] (conj a x))) [[]] xss)))

(declare finite-values)

(defn- map-values
  "Every value of map type t: a field of type (Opt T) left out where it is nil."
  [spec-ns e t]
  (let [ks (keys t)
        opt? #(and (seq? (get t %)) (= 'Opt (first (get t %))))]
    (some->> (cross (map #(finite-values spec-ns e (get t %)) ks))
             (map (fn [vs] (into {} (remove (fn [[k v]] (and (nil? v) (opt? k))) (map vector ks vs))))))))

(defn- refined-values
  "Every value of the refinement named t whose predicate holds."
  [spec-ns e t]
  (let [{:keys [base pred var]} (refinement e t)]
    (when-let [xs (finite-values spec-ns e base)]
      (if (true? pred) xs (filter (brun/pred-fn (symbol spec-ns) (list 'fn [var] pred)) xs)))))

(defn- form-values
  "Every value of the type form t, (Or ..), (Opt T) or (Tuple ..), or nil."
  [spec-ns e t]
  (let [parts (map #(finite-values spec-ns e %) (rest t))]
    (case (first t)
      Or (when (every? some? parts) (distinct (apply concat parts)))
      Opt (some->> (first parts) (cons nil))
      Tuple (cross parts)
      nil)))

(defn finite-values
  "Every value of type t of spec e (of spec-ns), when t is finite and small: a literal, (Or ..), Bool,
  (Opt T), a (Tuple ..), a map type of such fields, a refinement of one (its predicate
  held); nil when it is not."
  [spec-ns e t]
  (let [r (cond
            (or (keyword? t) (string? t) (integer? t) (boolean? t) (nil? t)) [t]
            (= 'Bool t) [false true]
            (seq? t) (form-values spec-ns e t)
            (map? t) (map-values spec-ns e t)
            (and (symbol? t) (refinement e t)) (refined-values spec-ns e t))]
    (when (and r (<= (count r) max-inputs)) (vec r))))

(defn initial-vars
  "The vars' initial values as the target's source gives them, {:name value}, or nil for a
  spec without vars; throws when a var's source gives none."
  [e]
  (when (seq (bvars/declared e))
    (let [inits (ind/init-values e)]
      (into {} (for [[sym] (bvars/declared e)]
                 (if (contains? inits sym)
                   [(keyword (name sym)) (get inits sym)]
                   (throw (ex-info (str "var `" sym "` has no initial value of data in the target's source,"
                                        " so the search has no state to start from")
                                   {::refused :vars}))))))))

(defn inputs-of
  "The values the first step is entered on: opts :inputs, else every value of :in when it is
  finite; throws when there are none."
  [spec-ns e opts]
  (or (:inputs opts)
      (finite-values spec-ns e (entry-type e))
      (throw (ex-info (str "the spec's :in, " (pr-str (entry-type e)) ", is no finite type, so the"
                           " search needs the values to start from: give :inputs")
                      {::refused :inputs}))))

;; --- the moves -------------------------------------------------------------------------------

(defn- along
  "The move from step s by position out to nxt with value v and vars vs."
  [out nxt v vs]
  (cond (keyword? nxt) {:ps [out {:kind :end :out nxt :v v}] :to [nxt [v vs]]}
        (seq? nxt) (throw (ex-info "steps run at once, which the model checker does not take"
                                   {:writ.spec.env-run/open true}))
        :else {:ps [out {:kind :step :step nxt :v v}] :to [nxt [v vs]]}))

(defn- code-move
  "The move of step s's code from value x, the vars vs set as it runs: a move, :stuck, or
  nil for a wait step."
  [{:keys [steps waits]} refs depth s x vs]
  (when-not (contains? waits s)
    (let [st (get steps s)
          [r vs'] (if (seq refs)
                    (vars/with-vars* (mapv (fn [r] [r (get vs (keyword (name (symbol r))))]) refs)
                                     (fn [] (let [r (brun/take-step st x depth)] [r (vars/values-of refs)])))
                    [(brun/take-step st x depth) vs])]
      (cond (map? r) (throw (ex-info (str "a nested spec's run was cut off at " depth " steps")
                                     {:writ.spec.env-run/open true}))
            (nil? (first r)) :stuck
            :else (let [[o v] r]
                    (along {:kind :outcome :step s :outcome o :v v} (get-in st [:edges o]) v vs'))))))

(defn moves-of
  "The moves of machine m from step s on [x vs], x the value and vs the vars: the step's
  code, when it has some, and every event enabled there (an event leaves the vars as they
  are); :stuck when the code's result is in none of its outcomes and nothing else is
  enabled; none from an outcome in :out, where a run ends."
  [m refs depth s [x vs]]
  (if (keyword? s)
    []
    (let [code (code-move m refs depth s x vs)
          evs (for [{:keys [event to value] p :with} (env-run/enabled (get (:env m) s) x)]
                (along (cond-> {:kind :outcome :step s :outcome event :env true :v value} p (assoc :with p))
                       to value vs))]
      (if (and (= :stuck code) (empty? evs))
        :stuck
        (vec (concat (when (map? code) [code]) evs))))))

;; --- the graph -------------------------------------------------------------------------------

(defn- label-of
  "The label of the move whose positions are ps."
  [ps]
  (let [o (first ps)]
    (cond-> {:step (:step o)}
      (:env o) (assoc :event (:outcome o) :env true)
      (not (:env o)) (assoc :outcome (:outcome o))
      (:with o) (assoc :with (:with o)))))

(defn- action-stats
  "Veil's actionStats: per label (without its parameters), the successors it generated and
  the states it first reached."
  [{:keys [parents]} generated]
  (let [distinct* (frequencies (for [[_ [prev ps]] parents :when prev] (dissoc (label-of ps) :with)))]
    (into (sorted-map-by #(compare (pr-str %1) (pr-str %2)))
          (for [l (set (concat (keys generated) (keys distinct*)))]
            [l {:states-generated (get generated l 0) :distinct-states (get distinct* l 0)}]))))

(defn- termination
  [r opts]
  (cond (= :found (:verdict r)) {:kind :found}
        (= :open (:verdict r)) (if (:cap r) {:kind :max-states :max (:cap r)} {:kind :open :why (:why r)})
        (:bounded r) {:kind :reached-depth-bound :depth (:max-steps opts)}
        :else {:kind :explored-all-reachable-states}))

(defn- position
  "Position p with its value [x vs] split: :v the value, the vars on it by symbol."
  [p]
  (if (and (contains? p :v) (vector? (:v p)) (= 2 (count (:v p))))
    (let [[x vs] (:v p)]
      (into (assoc p :v x) (for [[k v] vs] [(symbol (name k)) v])))
    p))

(defn code-of
  "The values of target's vars now, {sym value}: what a search ran as the code."
  [target]
  (into {} (for [[sym v] (try (ns-interns (the-ns target)) (catch Throwable _ {}))]
             [sym (try (deref v) (catch Throwable _ ::unbound))])))

(defn- moves-by-id
  "A state's moves ms as the search took them, each {:to id :ps}, id the state's id
  (key kf of a value); :stuck, or nil for a state not explored."
  [ms id kf]
  (cond (= :stuck ms) :stuck
        ms (vec (for [{:keys [ps to]} ms
                      :let [[s v] to i (when to (id [s (kf v) nil]))]
                      :when i]
                  {:to i :ps ps}))))

(defn graph-of
  "The public graph (see the namespace doc) of search result r."
  [r opts var-syms]
  (let [{:keys [nodes parents succs depth stuck cut moves]} (:graph r)
        order (sort-by (fn [k] [(get depth k) (pr-str k)]) (keys parents))
        id (zipmap order (range))
        kf (or (:key opts) identity)
        state (fn [k] (let [[s [x vs]] (get nodes k)]
                        {:id (id k) :step s :value x :vars vs :depth (get depth k)}))]
    {:states (mapv state order)
     :init (vec (for [k order :when (nil? (get parents k))] (id k)))
     :edges (vec (for [k order, [k' ps] (sort-by (comp id key) (get succs k)) :when (id k')]
                   {:from (id k) :to (id k') :label (label-of ps)}))
     :deadlocks (vec (for [k order :let [[s] (get nodes k)]
                           :when (and (contains? succs k) (empty? (get succs k)) (not (contains? cut k))
                                      ((:wait? opts) s))]
                       (id k)))
     :stuck (vec (keep id stuck))
     :moves (when moves (mapv #(moves-by-id (get moves %) id kf) order))
     :termination (cond-> (termination r opts) (:key r) (assoc :id (id (:key r))))
     :constrained (get-in r [:stats :constrained] 0)
     :stats (-> (:stats r) (dissoc :generated) (assoc :action-stats (action-stats (:graph r) (get-in r [:stats :generated]))))
     :path (fn [i] (mapv position (ss/path-to parents (nth order i) (:start-ps (:graph r)))))
     :chain (fn [i] (loop [k (nth order i) acc ()]
                      (if k (recur (first (get parents k)) (cons (id k) acc)) (vec acc))))
     :vars var-syms}))

(defn machine
  "The machine of spec-ns's spec (writ.spec.behaviour-run), with its vars' references."
  [spec-ns]
  (let [e (get @registry (symbol spec-ns))]
    {:e e :m (brun/machine-of (symbol spec-ns) e #{}) :refs (vars/refs-of e)}))

(defn explore
  "The state graph of spec-ns's spec (see the namespace doc).  opts: :inputs, :constraint
  (fn [step value vars]), :max-steps, :max-states, :goal (fn [state] true where the search
  stops), :depth (the steps a nested spec's run may take)."
  [spec-ns opts]
  (let [{:keys [e m refs]} (machine spec-ns)
        depth (or (:depth opts) brun/default-depth)
        vs0 (initial-vars e)
        entry (ffirst (:behaviour-graph e))
        wait? #(contains? (:waits m) %)
        con (:constraint opts)
        goal (:goal opts)
        skey (fn [[x vs]] [(state-key x) (state-key vs)])
        code (code-of (:target e))
        r (ss/search {:starts (for [x (inputs-of spec-ns e opts)] [entry [x vs0]])
                      :moves #(moves-of m refs depth %1 %2)
                      :wait? wait?
                      :key skey
                      :graph? true
                      :all-moves? true
                      :label #(dissoc (label-of %) :with)
                      :max-steps (:max-steps opts)
                      :max-states (:max-states opts)
                      :constraint (when con (fn [s [x vs]] (con s x vs)))
                      :goal (when goal (fn [s [x vs] _] (goal {:step s :value x :vars vs})))})]
    (assoc (graph-of r (assoc opts :wait? wait? :key skey)
                     (mapv first (bvars/declared e)))
           :spec (symbol spec-ns) :depth depth :code code)))
