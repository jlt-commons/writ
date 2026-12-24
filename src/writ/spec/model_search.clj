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
                     for an event, :env true, {:step s :agent a :action f} for agent var a
                     running its next pending action, f, where the run is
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
  a hash map) but not the iteration order of an unsorted map or set.

  Steps at once, as writ.spec.behaviour-run's walks and the temporal patterns' merges take
  them: an `all` starts its branches together, and each moves in turn, every order taken,
  so a fork's state is where each branch is (:par {:join j :bs [{:step :v} | {:member :o
  :v} ..] :at i}): the state is branch i's, the one that moved last, at its step with its
  value, or at the join it reached.  The last branch to reach the join takes the join's
  outcome, combined as writ.run combines it, and its edge on.  An `any` goes on from each
  of its steps, the one that wins the race.  A nested spec is taken as the outer spec
  sees it, its :in and :out alone: from a value, each outcome its edges take with every
  value of the shape its :out gives it, when that is a finite type (else the search is
  open), the vars as they were where no code it runs touches them
  (writ.spec.behaviour-vars/nested-frame; else open); `run-moves` are the moves its own
  runs make, which a violation's run is held to."
  (:require [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec.behaviour-route :refer [entry-type]]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.env-run :as env-run]
            [writ.spec.wraps :as wraps]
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

(def ^:private ^:dynamic *keys*
  ;; in a search's scope (with-state-keys), each collection keyed so far, by identity
  nil)

(def ^:private max-kept-keys
  "The most collections a search's scope keeps the keys of before it starts again."
  1000000)

(defn with-state-keys
  "f called with a scope in which state-key keys a collection it has keyed before by the key
  it gave it.  A step that changes one var of a state shares the rest of it with the state
  before, and keying each successor anew sorted every set in it again (writ-c7d.146).  The
  collection is the one met before, not one = to it, so the key is the one state-key gives."
  [f]
  (binding [*keys* (java.util.IdentityHashMap.)] (f)))

(def ^:private ^:dynamic *staged*
  ;; in a scope of staging-keys, the collections keyed since drop-staged-keys!, by identity,
  ;; kept only once keep-keys! keeps them
  nil)

(defn staging-keys
  "f called with a scope in which, inside with-state-keys, a collection state-key keys is
  staged, not kept: kept by keep-keys!, of a value a search stored, and let go by
  drop-staged-keys!.  A search keys every successor of a state, and most are states seen
  already, whose collections then stay alive in the scope's keys until it ends, about 4 KB a
  state of Tendermint (writ-c7d.167)."
  [f]
  (binding [*staged* (java.util.IdentityHashMap.)] (f)))

(defn- keep-key!
  "Collection x keyed by k, in the scope's kept keys."
  [^java.util.IdentityHashMap c x k]
  (when (> (.size c) max-kept-keys) (.clear c))
  (.put c x k))

(defn keep-keys!
  "Keep the staged keys of value x's collections, at every depth, in the scope's keys."
  [x]
  (let [^java.util.IdentityHashMap c *keys* ^java.util.IdentityHashMap st *staged*]
    (when (and c st)
      (letfn [(walk [y]
                (when (coll? y)
                  (when-let [k (.get st y)]
                    (keep-key! c y k)
                    (run! walk (if (map? y) (concat (keys y) (vals y)) (seq y))))))]
        (walk x)))))

(defn drop-staged-keys!
  "Let go of the keys staged and not kept."
  []
  (when-let [^java.util.IdentityHashMap st *staged*] (.clear st)))

(defn kept-key-colls
  "The collections the scope keeps the keys of, as a set (for tests)."
  []
  (set (.keySet ^java.util.IdentityHashMap *keys*)))

(declare state-key*)

(defn state-key
  "A key of value x that tells apart what Clojure's = merges and code could see: each
  collection tagged with its kind (vector, list or seq, map, sorted map, set, sorted set,
  record type), each number with its class and printed form (so -0.0 is not 0.0), a NaN
  the same as a NaN, a list apart from another seq.  A vector's, a seq's and a sorted collection's
  items are kept in their order; an unsorted map's or set's are not, as their iteration
  order is not the value's: two = maps are one state whatever order they iterate in.  Jolt
  can even give one map literal back in another order later in a run (writ-r5m)."
  [x]
  (let [^java.util.IdentityHashMap c *keys* ^java.util.IdentityHashMap st *staged*]
    (if (and c (coll? x))
      (or (.get c x)
          (and st (.get st x))
          (let [k (state-key* x)]
            (if st (.put st x k) (keep-key! c x k))
            k))
      (state-key* x))))

(defn- state-key*
  "state-key of x, its items keyed by state-key."
  [x]
  (let [entries (fn [m] (mapv (fn [[k v]] [(state-key k) (state-key v)]) m))]
    (cond
      (record? x) [:record (str (type x)) (in-key-order (entries x))]
      (map? x) (if (sorted? x) [:sorted-map (entries x)] [:map (in-key-order (entries x))])
      (set? x) (if (sorted? x) [:sorted-set (mapv state-key x)] [:set (in-key-order (map state-key x))])
      (vector? x) [:vector (mapv state-key x)]
      (seq? x) [(if (list? x) :list :seq) (mapv state-key x)]
      ;; a long, the common number, stands for itself; another number is tagged with its
      ;; class, so 1 and 1.0 stay apart
      (instance? Long x) x
      ;; a NaN is not = to itself, so its key is a NaN's, not the NaN
      (and (number? x) (not= x x)) [(str (class x)) :NaN]
      ;; by its printed form: -0.0 is = to 0.0, and code can tell them apart (str, 1/x)
      (number? x) [(str (class x)) (str x)]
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

(defn- subsets
  "Every subset of xs, as sets, the smaller first; nil past max-inputs of them."
  [xs]
  (when (< (count xs) 10)
    (sort-by count (reduce (fn [acc x] (concat acc (map #(conj % x) acc))) [#{}] xs))))

(defn- form-values
  "Every value of the type form t, (Or ..), (Opt T), (Tuple ..) or (Set T), or nil."
  [spec-ns e t]
  (let [parts (map #(finite-values spec-ns e %) (rest t))]
    (case (first t)
      Or (when (every? some? parts) (distinct (apply concat parts)))
      Opt (some->> (first parts) (cons nil))
      Tuple (cross parts)
      Set (some-> (first parts) subsets)
      nil)))

(defn finite-values
  "Every value of type t of spec e (of spec-ns), when t is finite and small: a literal, (Or ..), Bool,
  (Opt T), a (Tuple ..), a (Set T) of a T of fewer than ten values, a map type of such
  fields, a refinement of one (its predicate held); nil when it is not."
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

(defn- open! [msg] (throw (ex-info msg {:writ.spec.env-run/open true})))

(defn- join-of
  "The join step the branches of the `all` b..s reach in machine m's steps: the first join
  step their edges lead to, breadth first from the first branch."
  [{:keys [steps]} bs]
  (loop [q (vec bs) seen #{}]
    (if-let [s (first q)]
      (cond (bgraph/join-step? s) s
            (or (contains? seen s) (not (symbol? s))) (recur (subvec q 1) seen)
            :else (recur (into (subvec q 1) (mapcat bgraph/targets (vals (get-in steps [s :edges])))) (conj seen s)))
      (open! (str "the steps " (vec bs) " start reach no join")))))

(defn- entered [b v] {:kind :step :step b :v v})

(defn- on
  "Move mv with the vars vs on each of its positions, by symbol, as a trace's states
  carry them."
  [vs mv]
  (update mv :ps (fn [ps] (mapv #(brun/with-vars-on % vs) ps))))

(defn- along
  "The moves from position out (an outcome, its step's or a join's) to nxt with value v
  and vars vs, outside a fork's branches: to an outcome in :out, a step, each branch of
  an `any` (the one that wins the race), or the steps of an `all` at once.  An `all`'s
  state is its steps' positions together (`:par`), one move per branch entered last, the
  run's position: the step entered there, with the others entered before it."
  [m out nxt v vs]
  (mapv #(on vs %)
  (cond (keyword? nxt) [{:ps [out {:kind :end :out nxt :v v}] :to [nxt [v vs]]}]
        (and (seq? nxt) (= 'any (first nxt)))
        (vec (for [b (rest nxt)] {:ps [out (entered b v)] :to [b [v vs]]}))
        (seq? nxt)
        (let [bs (vec (rest nxt))
              j (join-of m bs)]
          (vec (for [i (range (count bs))]
                 {:ps (into [out] (map #(entered (nth bs %) v) (concat (remove #{i} (range (count bs))) [i])))
                  :to [(nth bs i) [v vs {:join j :bs (mapv (fn [b] {:step b :v v}) bs) :at i}]]})))
        :else [{:ps [out (entered nxt v)] :to [nxt [v vs]]}])))

(defn- run-code
  "Step s's code (st, its machine entry) run on x with the vars vs set: [result vars'],
  the result [outcome value r], [nil ..] for one in none of its outcomes."
  [st refs depth x vs]
  (if (seq refs)
    (vars/with-vars* (mapv (fn [r] [r (get vs (keyword (name (symbol r))))]) refs)
                     (fn [] (let [r (brun/take-step st x depth)] [r (vars/values-of refs)])))
    [(brun/take-step st x depth) vs]))

(defn nested-values
  "Every value nested step s's interface gives outcome o, the shape its :out gives it, when
  that is a finite type; nil when it is not."
  [s o]
  (when-let [[ins ie] (bgraph/spec-of s)]
    (finite-values ins ie (bh/inner-shape s o))))

(defn- nested-moves
  "The moves of nested step s, from any value: for each outcome its edges take, every value the
  nested spec's interface gives it, as the outer spec sees a nested one (its :in and :out
  alone).  A shape that is no finite type, or vars, leave the move to the search open.
  With ends, a fn of the outcome, the values it gives instead."
  ([m refs s vs] (nested-moves m refs s vs nil))
  ([m refs s vs ends]
  ;; the outer vars across it: kept, when no code the nested spec runs touches them
  ;; (writ.spec.behaviour-vars/nested-frame); else the move is not taken
  (when-let [why (and (seq refs) (get-in m [:nested-frames s]))]
    (open! why))
  (let [st (get-in m [:steps s])]
    (vec (for [[o nxt] (sort-by (comp str key) (:edges st))
               :let [ys (if ends
                          (ends o)
                          (or (nested-values s o)
                              (open! (str "`" s "` is a nested spec whose :out gives " o " a shape, "
                                          (pr-str (bh/inner-shape s o)) ", that is no finite type, so the search "
                                          "cannot take every value its interface allows"))))]
               y ys
               :let [v (brun/passed st o y)]
               mv (along m {:kind :outcome :step s :outcome o :v v :nested true} nxt v vs)]
           mv)))))

(defn run-moves
  "The moves nested step s of machine m makes from x, the outer vars vs, when its spec is
  run, not taken by its interface: one per end the nested spec's runs from x reach
  (writ.spec.behaviour-run/walks) within depth steps, the vars as they were."
  [m s x depth vs]
  (let [ends (keep :end (brun/walks (get-in m [:steps s :run]) x depth))]
    (nested-moves m nil s vs (fn [o] (distinct (for [[o' y] ends :when (= o o')] y))))))

(defn- code-moves
  "The moves of step s's code from value x, the vars vs set as it runs: moves, :stuck,
  or nil for a wait step."
  [{:keys [steps waits] :as m} refs depth s x vs]
  (cond
    (contains? waits s) nil
    (bgraph/nested? s) (nested-moves m refs s vs)
    :else
    (let [st (get steps s)
          [r vs'] (run-code st refs depth x vs)]
      (cond (map? r) (open! (str "a nested spec's run was cut off at " depth " steps"))
            (nil? (first r)) :stuck
            :else (let [[o v] r]
                    (along m {:kind :outcome :step s :outcome o :v v} (get-in st [:edges o]) v vs'))))))

(defn- joined
  "The join j's outcome and value once every branch has reached it, arrivals bs ({:member
  :o :v} each), as writ.spec.behaviour-run's walks combine them: [o v], o nil when its
  combination gives none."
  [{:keys [steps combine]} j bs]
  (let [st (get steps j)
        by (into {} (map (juxt :member identity) bs))
        os (mapv #(:o (get by %)) (:members st))
        vs (mapv #(:v (get by %)) (:members st))
        o (combine j os)]
    [o (cond (nil? o) nil
             (or (:combine st) (= :ok o)) vs
             :else (:v (get by (nth (:members st) (first (keep-indexed (fn [i x] (when (not= :ok x) i)) os))))))]))

(defn- branch-on
  "The moves of branch i of fork state par once its step b gave outcome o (its code's, or
  an event's when ev) with value v, the vars vs' after it: to the next step of the branch,
  or to the join; the last to reach it takes the join's outcome and its edge on.  :stuck
  when the join's combination gives none."
  [{:keys [steps] :as m} par i b [o v vs' ev]]
  (let [j (:join par)
        nxt (get-in steps [b :edges o])
        out (cond-> {:kind :outcome :step b :outcome o :v v}
              ev (assoc :env true)
              (:with ev) (assoc :with (:with ev)))]
    (cond
      (= j nxt)
      (let [bs (assoc (:bs par) i {:member b :o o :v v})]
        (if (every? :member bs)
          (let [[jo jv] (joined m j bs)]
            (if (nil? jo)
              :stuck
              (mapv #(update % :ps (fn [ps] (into [(brun/with-vars-on out vs')] ps)))
                    (along m {:kind :outcome :step j :outcome jo :v jv} (get-in steps [j :edges jo]) jv vs'))))
          [(on vs' {:ps [out] :to [j [v vs' (assoc par :bs bs :at i)]]})]))
      (symbol? nxt)
      [(on vs' {:ps [out (entered nxt v)] :to [nxt [v vs' (assoc par :bs (assoc (:bs par) i {:step nxt :v v}) :at i)]]})]
      :else (open! (str "`" b "`'s outcome " o " leaves its fork's branch for " (pr-str nxt))))))

(defn- branch-move
  "The moves of branch i of fork state par, at step b on value x, the vars vs: its code
  run, unless b waits, and every event enabled there (each with the vars set, as at a
  step outside a fork), each on to the branch's next step or the join (branch-on).
  :stuck when nothing is enabled and the code's result is in none of its outcomes, or the
  join's combination gives none."
  [{:keys [steps env waits] :as m} refs depth par i vs]
  (let [{b :step x :v} (nth (:bs par) i)]
    (when (bgraph/nested? b) (open! (str "`" b "` is a nested spec on a fork's branch")))
    (let [code (when-not (contains? waits b)
                 (let [[r vs'] (run-code (get steps b) refs depth x vs)]
                   (cond (map? r) (open! (str "a nested spec's run was cut off at " depth " steps"))
                         (nil? (first r)) :stuck
                         :else (let [[o v] r] [[o v vs' nil]]))))
          evs (for [{:keys [event value vars] :as f} (env-run/enabled (get env b) x refs vs)]
                [event value vars (select-keys f [:with])])
          ms (map #(branch-on m par i b %) (concat (when (vector? code) code) evs))]
      (cond (and (= :stuck code) (empty? evs)) :stuck
            (and (seq ms) (every? #(= :stuck %) ms)) :stuck
            :else (vec (mapcat #(when (vector? %) %) ms))))))

(defn- par-moves
  "The moves from fork state par, the vars vs: each branch still at a step takes its next,
  in any order (every interleaving); :stuck when none can."
  [m refs depth par vs]
  (let [ms (for [i (range (count (:bs par))) :when (:step (nth (:bs par) i))]
             (branch-move m refs depth par i vs))]
    (if (and (seq ms) (every? #(= :stuck %) ms))
      :stuck
      (vec (mapcat #(when (vector? %) %) ms)))))

(defn moves-of
  "The moves of machine m from step s on [x vs par], x the value, vs the vars and par,
  inside the steps an `all` starts, their positions together ({:join j :bs [{:step :v} |
  {:member :o :v} ..] :at i}, s the step of branch i, or the join it reached): the step's
  code, when it has some, and every event enabled there, each run with the vars set to
  vs and read after it (an event's guard reads them, its :by may update them), the vars
  on each position by symbol; in a fork, each branch's next move; and each agent var with
  an action pending running it.  :stuck when the code's result is in none of
  its outcomes and nothing else is enabled; none from an outcome in :out, where a run
  ends.  A nested spec moves as its interface allows (nested-moves)."
  [m refs depth s [x vs par]]
  (let [;; an agent with an action pending may run it at any time, the run staying where it
        ;; is, after it ends too (writ.spec.behaviour-run/agent-moves)
        ags (for [mv (brun/agent-moves refs s x vs)]
              (cond-> mv par (update :to (fn [[s' [x' vs']]] [s' [x' vs' par]]))))]
    (cond
      (keyword? s) (vec ags)
      par (let [ms (par-moves m refs depth par vs)]
            (cond (seq ags) (vec (concat (when (vector? ms) ms) ags))
                  :else ms))
      :else
      (let [code (code-moves m refs depth s x vs)
            evs (for [{:keys [event to value] p :with vs' :vars} (env-run/enabled (get (:env m) s) x refs vs)
                      mv (along m (cond-> {:kind :outcome :step s :outcome event :env true :v value} p (assoc :with p))
                                to value vs')]
                  mv)]
        (if (and (= :stuck code) (empty? evs) (empty? ags))
          :stuck
          (vec (concat (when (vector? code) code) evs ags)))))))

;; --- the graph -------------------------------------------------------------------------------

(defn- label-of
  "The label of the move whose positions are ps."
  [ps]
  (let [o (first ps)]
    (if (= :agent (:kind o))
      {:step (or (:step o) (:out o)) :agent (:agent o) :action (:outcome o)}
    (cond-> {:step (:step o)}
      (:env o) (assoc :event (:outcome o) :env true)
      (not (:env o)) (assoc :outcome (:outcome o))
      (:with o) (assoc :with (:with o))))))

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
        (= :open (:verdict r)) (if (:cap r)
                                 {:kind :max-states :max (:cap r)}
                                 (cond-> {:kind :open :why (:why r)} (:limit r) (assoc :limit (:limit r))))
        (:bounded r) {:kind :reached-depth-bound :depth (:max-steps opts)}
        :else {:kind :explored-all-reachable-states}))

(defn start-position
  "The position a run starts at, step s entered on x with the vars vs, on it by symbol."
  [s [x vs]]
  (brun/with-vars-on {:kind :step :step s :v x} vs))

(defn code-of
  "The values of target's vars now, {sym value}: what a search ran as the code.  A fn a
  check wrapped with its signature's checks (writ.spec.wraps) is the fn it wraps: a check
  wraps the target anew in each phase, and the code is the same in each; a fn redefined is
  another value, wrapped or not."
  [target]
  (into {} (for [[sym v] (try (ns-interns (the-ns target)) (catch Throwable _ {}))]
             [sym (try (wraps/unwrapped (deref v)) (catch Throwable _ ::unbound))])))

(defn- char-cmp [a b] (compare (int a) (int b)))

(defn- first-char
  "The first character of x printed."
  [x]
  (if (vector? x) \[ (first (pr-str x))))

(defn- unsure! [] (throw (ex-info "printed-compare: unsure" {::unsure true})))

(declare printed-cmp)

(defn- sure
  "Characters' order c, unless they are the same, where the walk cannot tell."
  [c]
  (if (zero? c) (unsure!) c))

(defn- next-char
  "The character of vector v printed after its first i items: \"]\" past the last, else the
  first of item 0, or the space before item i."
  [v i]
  (cond (= i (count v)) \]
        (zero? i) (first-char (nth v 0))
        :else \space))

(defn- item-cmp
  "Item i of vectors a and b as printed-cmp gives it, within the vectors: nil when the
  items print the same."
  [a b i]
  (let [r (printed-cmp (nth a i) (nth b i))]
    (cond (= 0 r) nil
          (number? r) r
          ;; a's item printed is a beginning of b's: what follows it in a against b's next
          (= ::a-prefix (first r)) (sure (char-cmp (next-char a (inc i)) (second r)))
          :else (sure (char-cmp (second r) (next-char b (inc i)))))))

(defn- vector-cmp
  "printed-cmp of vectors a and b: \"[\", their items printed and apart by a space, \"]\"."
  [a b]
  (let [na (count a) nb (count b)]
    (loop [i 0]
      (cond (and (= i na) (= i nb)) 0
            (or (= i na) (= i nb)) (sure (char-cmp (next-char a i) (next-char b i)))
            :else (or (item-cmp a b i) (recur (inc i)))))))

(defn- printed-cmp
  "a and b, state keys, as their printed forms compare: a number, 0 for the same, or [::a-prefix
  c] when a's is a proper beginning of b's, c b's character past it ([::b-prefix c] the other
  way).  A vector prints self-delimited, so only a leaf is a beginning of another."
  [a b]
  (cond
    (identical? a b) 0
    (and (vector? a) (vector? b)) (vector-cmp a b)
    (vector? b) (let [c (char-cmp (first-char a) \[)] (if (zero? c) (unsure!) c))
    (vector? a) (let [c (char-cmp \[ (first-char b))] (if (zero? c) (unsure!) c))
    :else (let [sa (pr-str a) sb (pr-str b)]
            (cond (= sa sb) 0
                  (and (< (count sa) (count sb)) (.startsWith ^String sb sa)) [::a-prefix (.charAt ^String sb (count sa))]
                  (and (< (count sb) (count sa)) (.startsWith ^String sa sb)) [::b-prefix (.charAt ^String sa (count sb))]
                  :else (compare sa sb)))))

(defn printed-compare
  "The order of state keys a and b's printed forms, (compare (pr-str a) (pr-str b)) in sign,
  found without printing them whole: a Tendermint state's key prints to about 10000
  characters, and a layer of 50000 of them printed at once filled a 4 GB heap
  (writ-c7d.167).  The parts a and b share are skipped, and only leaves are printed; where
  the walk cannot tell, the printed forms are compared."
  [a b]
  (let [r (try (printed-cmp a b)
               (catch clojure.lang.ExceptionInfo e
                 (if (::unsure (ex-data e)) ::unsure (throw e))))]
    (cond (= ::unsure r) (compare (pr-str a) (pr-str b))
          (number? r) r
          (= ::a-prefix (first r)) -1
          :else 1)))

(defn- moves-by-id
  "A state's moves ms as the search kept them (writ.spec.state-search's :keyed-moves?), each
  {:to id :ps}, id the id of the state's key; :stuck, or nil for a state not explored."
  [ms id]
  (cond (= :stuck ms) :stuck
        ms (vec (for [{:keys [ps key]} ms
                      :let [i (when key (id key))]
                      :when i]
                  {:to i :ps ps}))))

(defn- first-moves
  "The first of moves ms (keyed) to each state, {key positions}, as a search's :succs
  keeps them."
  [ms]
  (reduce (fn [m {:keys [ps key]}] (if (or (nil? key) (contains? m key)) m (assoc m key ps))) {} ms))

(defn graph-of
  "The public graph (see the namespace doc) of search result r, a search with
  :keyed-moves?.  It holds nothing of the search's store, its keys or the states' moves as
  the search took them: its :path and :chain read vectors of ids (writ-c7d.167)."
  [r opts var-syms]
  (let [{:keys [nodes parents depth stuck cut moves start-ps]} (:graph r)
        ;; by depth, then by printed key, a layer at a time and each key printed only where it
        ;; differs from the one it is compared with (writ-c7d.151, .167: printed whole, the keys
        ;; of one layer of Tendermint's rounds 0 and 1 filled a 4 GB heap)
        order (into [] (mapcat (fn [[_ ks]] (sort printed-compare ks)))
                    (sort-by key (group-by #(get depth %) (keys parents))))
        id (zipmap order (range))
        state (fn [k] (let [[s [x vs par]] (get nodes k)]
                        (cond-> {:id (id k) :step s :value x :vars vs :depth (get depth k)}
                          par (assoc :par par))))
        ;; each state's parent's id and the positions of the move from it, by id
        up (mapv #(let [[prev ps] (get parents %)] (when prev [(id prev) ps])) order)
        starts (mapv #(get start-ps %) order)]
    {:states (mapv state order)
     :init (vec (for [k order :when (nil? (get parents k))] (id k)))
     :edges (vec (for [k order
                       :let [ms (get moves k)]
                       :when (vector? ms)
                       [k' ps] (sort-by (comp id key) (first-moves ms)) :when (id k')]
                   {:from (id k) :to (id k') :label (label-of ps)}))
     :deadlocks (vec (for [k order :let [[s] (get nodes k) ms (get moves k)]
                           :when (and (vector? ms) (not-any? :key ms) (not (contains? cut k))
                                      ((:wait? opts) s))]
                       (id k)))
     :stuck (vec (keep id stuck))
     :moves (when moves (mapv #(moves-by-id (get moves %) id) order))
     :termination (cond-> (termination r opts) (:key r) (assoc :id (id (:key r))))
     :constrained (get-in r [:stats :constrained] 0)
     :stats (-> (:stats r) (dissoc :generated) (assoc :action-stats (action-stats (:graph r) (get-in r [:stats :generated]))))
     ;; writ.spec.state-search/path-to, over ids
     :path (fn [i] (loop [i i acc ()]
                     (if-let [[prev ps] (nth up i)]
                       (recur prev (concat ps acc))
                       (vec (concat (nth starts i) acc)))))
     :chain (fn [i] (loop [i i acc ()]
                      (if i (recur (first (nth up i)) (cons i acc)) (vec acc))))
     :vars var-syms}))

(defn machine
  "The machine of spec-ns's spec (writ.spec.behaviour-run), with its vars' references."
  [spec-ns]
  (let [e (get @registry (symbol spec-ns))
        refs (vars/refs-of e)]
    {:e e :refs refs
     :m (cond-> (brun/machine-of (symbol spec-ns) e #{})
          ;; why each nested step may change the vars (nil: it keeps them)
          (seq refs) (assoc :nested-frames (into {} (for [[s] (:behaviour-graph e) :when (bgraph/nested? s)]
                                                       [s (bvars/nested-frame e s)]))))}))

(defn explore
  "The state graph of spec-ns's spec (see the namespace doc).  opts: :inputs, :constraint
  (fn [step value vars]), :max-steps, :max-states, :max-heartbeats and :timeout-ms (a budget
  of its own, in place of the law's it runs in, writ.spec.state-search/budget), :goal (fn [state] true where the search
  stops; a state inside a fork carries :par), :depth (the steps a nested spec's run may take)."
  [spec-ns opts]
  (let [{:keys [e m refs]} (machine spec-ns)
        depth (or (:depth opts) brun/default-depth)
        vs0 (initial-vars e)
        entry (ffirst (:behaviour-graph e))
        wait? #(contains? (:waits m) %)
        con (:constraint opts)
        goal (:goal opts)
        skey (fn [[x vs par]] (cond-> [(state-key x) (state-key vs)] par (conj (state-key par))))
        code (code-of (:target e))
        r (with-state-keys
            #(staging-keys
              (fn [] (ss/search {:starts (for [x (inputs-of spec-ns e opts)] [entry [x vs0]])
                      :start-position start-position
                      ;; a state's successors' keys staged, the stored ones' kept
                      :moves (fn [s v] (drop-staged-keys!) (moves-of m refs depth s v))
                      :stored (fn [[_ v]] (run! keep-keys! v))
                      :wait? wait?
                      :key skey
                      :graph? true
                      :all-moves? true
                      :keyed-moves? true
                      :label #(dissoc (label-of %) :with)
                      :max-steps (:max-steps opts)
                      :max-states (:max-states opts)
                      :max-heartbeats (:max-heartbeats opts)
                      :timeout-ms (:timeout-ms opts)
                      :constraint (when con (fn [s [x vs]] (con s x vs)))
                      :goal (when goal (fn [s [x vs par] _] (goal (cond-> {:step s :value x :vars vs} par (assoc :par par)))))}))))]
    (assoc (graph-of r (assoc opts :wait? wait?) (mapv first (bvars/declared e)))
           :spec (symbol spec-ns) :depth depth :code code)))
