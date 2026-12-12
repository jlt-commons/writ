(ns writ.spec.env-graph
  "A behaviour spec's environment, as its `on` forms give it: the events
  that may arrive at each step, where each leads, and the wait steps, the
  steps whose every outcome is an event.  Data only; writ.spec.env-run
  runs the events and writ.spec.behaviour-env makes their checks.

  Next, as TLA+ writes it, is a disjunction of actions.  Here a run at a
  step may take any enabled action there: the step itself (its code),
  or an event of an `on` that names the step, its guard holding for some
  parameters.  An `on` whose :with is shared is one action, as quint's
  `nondet p = S.oneOf() any { a(p), b(p) }` is; each other event is an
  action of its own.")

(defn ons
  "The `on` forms of e, each {:from :events [[event spec] ..] :with}."
  [e]
  (:behaviour-ons e))

(defn env?
  "Does e have events?"
  [e]
  (boolean (seq (ons e))))

(defn- graph-steps [e] (map first (:behaviour-graph e)))

(defn- join-name? [s] (and (symbol? s) (.contains (name s) "&")))

(defn named
  "The steps an `on`'s :from names: itself, the steps of a vector, or, for
  :any, every step of the graph but a join."
  [e from]
  (cond (= :any from) (vec (remove join-name? (graph-steps e)))
        (vector? from) from
        :else [from]))

(defn- explicit?
  "Does an `on` name step by name (not by :any)?"
  [from step]
  (or (= from step) (and (vector? from) (some #{step} from))))

(defn wait-steps
  "The steps whose row in the graph is all events: each outcome of its row
  an event without :to of an `on` that names the step itself.  A wait step
  has no code."
  [e]
  (let [rows (into {} (:behaviour-graph e))]
    (set (for [[s edges] rows
               :when (seq edges)
               :let [evs (set (for [{:keys [from events]} (ons e)
                                    :when (explicit? from s)
                                    [ev spec] events
                                    :when (not (contains? spec :to))]
                                ev))]
               :when (every? #(contains? evs %) (keys edges))]
           s))))

(defn wait-step?
  "Is step a wait step of e?"
  [e step]
  (contains? (wait-steps e) step))

(defn groups-at
  "The actions of the environment at step of e: per `on` naming it,
  {:with shared :events [{:event :to :with :when :by}]}, each event's
  target its :to or the step's row's; a row event of another step is
  left out here (it is its own step's)."
  [e step]
  (let [row (get (into {} (:behaviour-graph e)) step)]
    (vec (for [{:keys [from events with]} (ons e)
               :when (some #{step} (named e from))
               :let [evs (vec (for [[ev spec] events
                                    :let [to (if (contains? spec :to) (:to spec) (get row ev))]
                                    :when to]
                                (assoc spec :event ev :to to)))]
               :when (seq evs)]
           {:with with :events evs}))))

(defn events-at
  "The events of the environment at step, flat."
  [e step]
  (vec (mapcat :events (groups-at e step))))

(defn env-steps
  "The steps some event may arrive at."
  [e]
  (set (filter #(seq (groups-at e %)) (graph-steps e))))

(defn env-edges
  "Every event edge, [step event target], the wait steps' rows included."
  [e]
  (vec (for [s (graph-steps e), {:keys [event to]} (events-at e s)] [s event to])))

(defn extra-edges
  "The event edges the graph's rows do not hold (an event's :to): step ->
  {event target}."
  [e]
  (reduce (fn [m [s ev t]] (if (contains? (get (into {} (:behaviour-graph e)) s) ev) m (assoc-in m [s ev] t)))
          {} (env-edges e)))

(defn full-graph
  "e's graph as {step {outcome target}} with every event an edge."
  [e]
  (merge-with merge (into {} (:behaviour-graph e)) (extra-edges e)))

(def reactive-depth
  "The steps a sampled run of a spec whose runs never end takes, unless
  the spec or the check gives :depth: quint's --max-steps default."
  20)

(defn reactive?
  "Does e's header give :out as empty, a spec whose runs never end, as a
  TLA+ spec's do?"
  [e]
  (and (contains? e :out) (empty? (:out e))))

(defn target-fns
  "The target's vars e's `on` forms call, resolved in spec-ns, as
  qualified symbols: the fns its events' guards, effects and sets are."
  [spec-ns e]
  (set (for [{:keys [events with]} (ons e)
             form (concat (map second with)
                          (mapcat (fn [[_ spec]] (concat (map second (:with spec)) [(:when spec) (:by spec)])) events))
             x (tree-seq coll? seq form)
             :when (symbol? x)
             :let [v (try (ns-resolve spec-ns x) (catch Throwable _ nil))]
             :when (and (var? v) (= (:target e) (ns-name (:ns (meta v)))))]
         (symbol (str (:target e)) (str (:name (meta v)))))))

(defn- event-error
  "What is wrong with event ev (spec) of an `on` from step s, row its row
  of the graph, waits the wait steps; nil when nothing is."
  [from s row waits ev spec]
  (cond
    (and (not (contains? spec :to)) (not (contains? row ev)) (not= :any from))
    (str "event " ev " at `" s "` leads nowhere: give it :to, or put it in `" s "`'s row")
    (and (contains? spec :to) (contains? row ev))
    (str "event " ev " at `" s "` has :to, but " ev " is an outcome in `" s
         "`'s row; an event the row names leads where the row says")
    (and (contains? row ev) (not (contains? waits s)))
    (str "step `" s "` mixes events from outside (" ev ") with outcomes of its code;"
         " an event at a step of code goes in `on` with :to")))

(defn- unknown-steps [e rows]
  (for [{:keys [from]} (ons e)
        s (if (= :any from) [] (if (vector? from) from [from]))
        :when (not (contains? rows s))]
    (str "`on " (pr-str from) "` names `" s "`, which is no step of the graph")))

(defn env-errors
  "What is wrong with e's `on` forms: a step the graph lacks, an event
  with nowhere to go, one that is also an outcome of the step's code, a
  step whose row mixes events and outcomes of its code, an event at a
  step that runs at once with others, and two events of one name at a
  step.  joined is the set of steps on the branches of a fork or joins."
  [e joined]
  (let [rows (into {} (:behaviour-graph e))
        waits (wait-steps e)]
    (vec
      (concat
        (unknown-steps e rows)
        (for [{:keys [from events]} (ons e)
              s (named e from)
              :when (contains? rows s)
              [ev spec] events
              :let [err (event-error from s (get rows s) waits ev spec)]
              :when err]
          err)
        (for [s (sort (env-steps e)) :when (contains? joined s)]
          (str "step `" s "` runs at once with others (or joins them), and an event from outside at it is not built"))
        (for [s (sort (env-steps e))
              [ev n] (frequencies (map :event (events-at e s)))
              :when (> n 1)]
          (str "event " ev " arrives at `" s "` from " n " `on` forms; an event is given once per step"))))))
