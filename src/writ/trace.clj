(ns writ.trace
  "The one format writ shows and reads a behaviour in: a run of a
  behaviour graph, a walk a law took, a law's counterexample run, a
  path through the graph that breaks a pattern, and the runs a spec's
  `recorded` holds to it.  The shape is that of the Informal Trace
  Format (ITF, as Apalache and Quint write it), in EDN rather than JSON,
  so values keep their own types (keywords, symbols, sets, maps, big
  numbers) and need no encoding:

    {:writ/trace 1                 the format's version
     :meta   {...}                 what the trace is of (below)
     :vars   [name ...]            the state variables its states carry
     :states [state ...]           what happened, in order
     :loop   nil | i}              a lasso: states i.. repeat forever

  A state is one of

    {:kind :step :step s :value x}                  s entered on x
    {:kind :outcome :step s :outcome o :value v}    s gave o, passing on v
    {:kind :end :out o :value v}                    the run ended in o
    {:kind :agent :agent a :outcome f}              agent var a ran its next
                                                    pending action, f, where
                                                    the run is (:step s or
                                                    :out o), between moves
    {:kind :par :branches [[state ...] ...]}        steps run at once:
                                                    an `all`'s branches,
                                                    or the steps an `any`
                                                    raced

  :value is left out where the trace keeps none.  An outcome state may
  also carry :own, the step's own value where `passes` hands on another,
  and :nested, the trace of the run of a nested spec the step was.  A
  state variable is a key of the state named in :vars (a symbol, so it
  never meets a field), its value the variable's in that state, as ITF
  keeps them.  Every value is one EDN carries, so a trace's text reads
  back as the trace: `problems` names a fn, an atom, a record or another
  host object, as ITF has no encoding of a Quint lambda.

  :meta says where the trace comes from and what it shows: :source
  (:writ.run, :walk, :graph, :recorded), :kind (:run, :counterexample,
  :violation, :path, :lasso), :target, :spec, :law, :pattern, :in,
  :end [outcome value], :error, :digested, :depth, :cut-off (the step a
  walk was cut off before), :stuck (a step's result was in none of its
  outcomes), :deadlock (the wait step a run stopped at, no action enabled
  there), :states (how many states a search explored).  Readers ignore
  meta keys they do not know.

  An outcome state with :env true is an event the environment brought
  (a spec's `on`), :with the parameters it drew, not an outcome of the
  step's code."
  (:require [clojure.edn :as edn]
            [clojure.string :as str]))

(def version "The version of the format these fns write." 1)

(def fields
  "The keys of a state that are the format's own; any other key must be
  a state variable named in :vars."
  #{:kind :step :outcome :out :value :own :nested :branches :env :with :agent})

(def kinds #{:step :outcome :end :par :agent})

(defn trace
  "A trace of meta and states; opts :vars and :loop."
  ([meta states] (trace meta states {}))
  ([meta states {:keys [vars loop]}]
   {:writ/trace version :meta meta :vars (vec vars) :states (vec states) :loop loop}))

(defn trace?
  "Is x a trace (by its :writ/trace tag; problems says whether it is a
  good one)?"
  [x]
  (and (map? x) (contains? x :writ/trace)))

;; --- the shape, checked ------------------------------------------------------------------------

(declare problems)

(defn- uncarried
  "The first part of x EDN cannot carry, so text of it would not read back as x (a fn, an
  atom, a record, any host object), as [part]; nil when EDN carries all of it."
  [x]
  (cond
    (or (nil? x) (boolean? x) (string? x) (char? x) (number? x) (keyword? x) (symbol? x)
        (uuid? x) (inst? x)) nil
    (record? x) [x]
    (map? x) (some uncarried (mapcat identity x))
    (or (vector? x) (set? x) (seq? x)) (some uncarried x)
    :else [x]))

(defn- carried-problem
  "Why value x, which what names, is no part of a trace, or nil when EDN carries it."
  [what x]
  (when-let [[part] (uncarried x)]
    (str what " holds " (pr-str part) ", which EDN cannot carry, so the trace would not read back")))

(declare state-problems)

(defn- kind-problems
  "What is wrong with state st, at where, for its kind."
  [vars where st]
  (case (:kind st)
    :step (when-not (symbol? (:step st)) [(str where " enters no step (:step a symbol)")])
    :outcome (concat (when-not (symbol? (:step st)) [(str where " is the outcome of no step (:step a symbol)")])
                     (when-not (keyword? (:outcome st)) [(str where " gives no :outcome (a keyword)")]))
    :end (when-not (keyword? (:out st)) [(str where " ends in no :out (a keyword)")])
    :agent (concat (when-not (symbol? (:agent st)) [(str where " names no agent (:agent a symbol)")])
                   (when-not (keyword? (:outcome st)) [(str where " runs no action (:outcome a keyword)")]))
    :par (if (and (vector? (:branches st)) (every? sequential? (:branches st)))
           (apply concat (map-indexed (fn [j b]
                                        (apply concat (map-indexed (fn [i s] (state-problems vars (str where ", branch " (inc j) ", state " (inc i)) s)) b)))
                                      (:branches st)))
           [(str where " has no :branches, a vector of state vectors")])
    [(str where " is of kind " (pr-str (:kind st)) ", not one of " (vec (sort kinds)))]))

(defn- state-problems
  "What is wrong with state st, at where, of a trace whose vars are vars."
  [vars where st]
  (if-not (map? st)
    [(str where " is " (pr-str st) ", not a map")]
    (let [extra (remove #(or (contains? fields %) (contains? vars %)) (keys st))]
      (concat
        (kind-problems vars where st)
        (when (contains? st :nested)
          (map #(str where ", its nested run: " %) (problems (:nested st))))
        (for [[k x] st
              :when (not (contains? #{:kind :nested :branches} k))
              :let [p (carried-problem (str where "'s " (if (symbol? k) (str "`" k "`") (pr-str k))) x)]
              :when p]
          p)
        (for [x extra] (str where " has " (pr-str x) ", which is neither a field of a state nor one of :vars"))))))

(defn problems
  "What is wrong with x as a trace, as messages; [] when nothing is."
  [x]
  (cond
    (not (map? x)) [(str (pr-str x) " is not a trace (a map tagged :writ/trace)")]
    (not= version (:writ/trace x)) [(str "a trace is tagged :writ/trace " version ", not " (pr-str (:writ/trace x)))]
    :else
    (let [{:keys [meta vars states loop]} x
          vs (set vars)]
      (vec (concat
             (if (or (nil? meta) (map? meta))
               (keep identity [(carried-problem ":meta" meta)])
               [":meta is not a map"])
             (when-not (or (nil? vars) (and (sequential? vars) (every? symbol? vars))) [":vars is not a vector of symbols"])
             (if (vector? states)
               (apply concat (map-indexed (fn [i s] (state-problems vs (str "state " (inc i)) s)) states))
               [":states is not a vector"])
             (when (and (some? loop) (not (and (int? loop) (vector? states) (< -1 loop (count states)))))
               [(str ":loop " (pr-str loop) " is not the index of a state")]))))))

(defn valid! [t]
  (when-let [ps (seq (problems t))]
    (throw (ex-info (str "not a writ trace: " (str/join "; " ps)) {:writ.trace/problems (vec ps)})))
  t)

(defn read-traces
  "The traces in EDN text s, one or a vector of them, each checked;
  throws naming what is wrong with the first that is not one."
  [s]
  (let [x (edn/read-string s)]
    (mapv valid! (if (trace? x) [x] x))))

;; --- positions, as a walk keeps them -------------------------------------------------------------

(declare from-run as-run)

(defn- kind-of [p]
  (or (:kind p)
      (cond (:par p) :par
            (contains? p :outcome) :outcome
            (contains? p :out) :end
            (contains? p :step) :step)))

(defn states-of
  "Positions ps, as writ.run and the walks keep them ({:step s :v x},
  with or without :kind; {:par [positions ...]}; :nested a run map), as
  states."
  [ps]
  (mapv (fn [p]
          (if (:par p)
            {:kind :par :branches (mapv states-of (:par p))}
            (cond-> (into {:kind (kind-of p)} (dissoc p :v :kind))
              (contains? p :v) (assoc :value (:v p))
              (:nested p) (update :nested #(if (trace? %) % (from-run %))))))
        ps))

(defn- positions-of [states]
  (mapv (fn [st]
          (if (= :par (:kind st))
            {:par (mapv positions-of (:branches st))}
            (cond-> (dissoc st :value)
              (contains? st :value) (assoc :v (:value st))
              (:nested st) (update :nested as-run))))
        states))

(defn positions
  "The states of trace t as the positions a walk keeps (states-of
  undone): :value as :v, a :par state as {:par [...]}, a nested trace
  as the run map as-run makes."
  [t]
  (positions-of (:states t)))

;; --- the producers' own shapes ---------------------------------------------------------------------

(defn from-run
  "The trace of r, a run map as writ.run keeps one ({:run target :in x
  :trace [position ...] :end [o v] :error msg :digested true :vars
  [name ...]})."
  [r]
  (trace (merge {:source :writ.run :kind :run :target (:run r)} (dissoc r :run :trace :n :vars))
         (states-of (:trace r))
         {:vars (:vars r)}))

(defn as-run
  "x, a trace or a run map of the shape writ.run kept before this format
  (read as it is), as the run map {:run :in :trace [position ...] :end
  ...} the recorded check reads."
  [x]
  (if (trace? x)
    (-> (:meta x)
        (dissoc :source :kind :target)
        (assoc :run (get-in x [:meta :target]) :trace (positions x))
        (cond-> (seq (:vars x)) (assoc :vars (:vars x))
                (:loop x) (assoc :loop (:loop x))))
    x))

(defn of-walk
  "The trace of walk w of a behaviour graph (writ.spec.behaviour-run/
  walks: :trace, :end, :cut-off), meta merged in."
  [w meta]
  (trace (cond-> (merge {:source :walk :kind :run} meta)
           (:end w) (assoc :end (:end w))
           (:cut-off w) (assoc :cut-off (:cut-off w))
           (not (or (:end w) (:cut-off w))) (assoc :stuck true))
         (states-of (:trace w))))

(defn order
  "The trace of order ps, one sequence of positions a run with steps at
  once may take (writ.spec.temporal/interleavings), meta merged in;
  :order true in meta shows it as one such order."
  [ps meta]
  (trace (merge {:source :walk :kind :run} meta) (states-of ps)))

(defn path
  "The trace of a path through the graph: hops [[step outcome] ...],
  then end, the outcome of the spec it ends in or the step it enters
  (nil for neither); no values.  With :loop, the states from that hop
  on repeat."
  ([hops end] (path hops end {}))
  ([hops end {:keys [loop meta]}]
   (trace (merge {:source :graph :kind (if loop :lasso :path)} meta)
          (concat (mapcat (fn [[s o]] [{:kind :step :step s} {:kind :outcome :step s :outcome o}]) hops)
                  (cond (keyword? end) [{:kind :end :out end}]
                        (some? end) [{:kind :step :step end}]))
          {:loop (when loop (* 2 loop))})))

;; --- as text ---------------------------------------------------------------------------------------

(declare show-states)

(defn- items
  "States as what they read as, a step entered and its outcome next to
  it as one hop."
  [states]
  (loop [ss (seq states) acc []]
    (if-let [[x & more] (seq ss)]
      (case (:kind x)
        :step (if (and (= :outcome (:kind (first more))) (= (:step x) (:step (first more))))
                (recur (rest more) (conj acc [:hop (:step x) (:outcome (first more)) (:env (first more)) (:with (first more))]))
                (recur more (conj acc (if (seq more) [:starts (:step x)] [:at (:step x)]))))
        :outcome (recur more (conj acc [:hop (:step x) (:outcome x) (:env x) (:with x)]))
        :end (recur more (conj acc [:end (:out x)]))
        :agent (recur more (conj acc [:agent (:agent x) (:outcome x)]))
        :par (recur more (conj acc [:par (mapv show-states (:branches x))]))
        (recur more (conj acc [:other x])))
      acc)))

(defn- item-text [[k a b env with]]
  (case k
    :hop (str a " " b (when with (str " " (pr-str with))) (when env " (from outside)"))
    :starts (str a " starts")
    :at (str a)
    :end (str a)
    :agent (str a " runs " (symbol (namespace b) (name b)) " (its agent)")
    :par (str "[" (str/join " | " a) "]")
    (pr-str a)))

(defn- show-states [states]
  (str/join " -> " (for [run (partition-by identity (items states))
                         :let [it (first run)]]
                     (str (item-text it)
                          (when (and (next run) (= :hop (first it))) (str " (" (count run) " times)"))))))

(defn show
  "Trace t as it reads on one line: each step and the outcome it gave,
  `a :ok -> b :paid -> :booked`, a step given one outcome several times
  running once with the count, a step entered with another's between
  as `s starts`, steps at once as `[branch | branch]`, and a lasso's
  loop after `then forever:`; then where a walk stopped short of an
  outcome of the spec."
  [t]
  (let [{:keys [states loop meta]} t
        body (if loop
               (let [pre (show-states (subvec states 0 loop))]
                 (str pre (when (seq pre) " -> ") "then forever: " (show-states (subvec states loop))))
               (show-states states))
        sep (if (seq body) " -> " "")]
    (str body
         (cond (:cut-off meta) (str sep (:cut-off meta) " ... (cut off at " (:depth meta) " steps)")
               (:error meta) (str " (stopped by " (pr-str (:error meta)) ")")
               (:deadlock meta) (str " (deadlocked at `" (:deadlock meta) "`: no action is enabled there)")
               (:stuck meta) " (a result in none of the step's outcomes)")
         (when (:order meta) " (one order the steps run at once may take)"))))
