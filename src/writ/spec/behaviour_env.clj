(ns writ.spec.behaviour-env
  "The laws a behaviour spec's environment (its `on` forms) makes, and what
  is wrong with its `on` forms that needs no run to see.

  - `g#deadlock`, for a graph with wait steps: no run reaches a wait step
    where no event is enabled, unless the spec's runs end there (they
    cannot: a wait step is no outcome of the spec).
  - `g:step:event`, per event: some run takes it, as `g:step:o` says some
    input takes an edge of a step's code.  An event no run can take is
    dead, as an action TLC or Veil reports with no states generated.

  Each ranges over :in and is decided per input by searching every state
  a run reaches (writ.spec.env-run/search), when the events' parameters
  are drawn from small sets and the states are few, else by sampled
  runs (quint's simulator), so they are tested, never proved."
  (:require [clojure.string :as str]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-route :refer [entry-type]]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.env-graph :as env]))

(defn uses
  "The target's fns e's events call, as a vector of the qualified names:
  a law over the environment hands them to the fn that runs it, so it
  says what those fns do."
  [spec-ns e]
  (vec (sort (env/target-fns spec-ns e))))

(defn env-errors
  "What is wrong with e's `on` forms: a step the graph lacks, an event
  with nowhere to go, one that is also an outcome of the step's code, a
  step whose row mixes events and outcomes of its code, an event at a
  step that runs at once with others, and two events of one name at a
  step.  joined is the set of steps on the branches of a fork or joins."
  [e joined]
  (let [rows (into {} (:behaviour-graph e))
        waits (env/wait-steps e)]
    (vec
      (concat
        (for [{:keys [from]} (env/ons e)
              s (if (= :any from) [] (if (vector? from) from [from]))
              :when (not (contains? rows s))]
          (str "`on " (pr-str from) "` names `" s "`, which is no step of the graph"))
        (for [{:keys [from events]} (env/ons e)
              s (env/named e from)
              :when (contains? rows s)
              [ev spec] events
              :let [row (get rows s)
                    err (cond
                          (and (not (contains? spec :to)) (not (contains? row ev)) (not= :any from))
                          (str "event " ev " at `" s "` leads nowhere: give it :to, or put it in `" s "`'s row")
                          (and (contains? spec :to) (contains? row ev))
                          (str "event " ev " at `" s "` has :to, but " ev " is an outcome in `" s
                               "`'s row; an event the row names leads where the row says")
                          (and (contains? row ev) (not (contains? waits s)))
                          (str "step `" s "` mixes events from outside (" ev ") with outcomes of its code;"
                               " an event at a step of code goes in `on` with :to"))]
              :when err]
          err)
        (for [s (sort (env/env-steps e)) :when (contains? joined s)]
          (str "step `" s "` runs at once with others (or joins them), and an event from outside at it is not built"))
        (for [s (sort (env/env-steps e))
              [ev n] (frequencies (map :event (env/events-at e s)))
              :when (> n 1)]
          (str "event " ev " arrives at `" s "` from " n " `on` forms; an event is given once per step"))))))

(defn- step-fns
  "The steps' fns, by name, as a law over runs hands them to the fn that
  runs it: the code the runs depend on."
  [e]
  (into {} (for [st (sort (bgraph/step-fns e))] [(str st) st])))

(defn- event-laws
  "g:step:event per event: some input's run takes it."
  [spec-ns e gname depth us]
  (for [[s ev _] (env/env-edges e)]
    {:name (symbol (str gname ":" s ":" (name ev)))
     :oid (str "behaviour." gname "." s "." (name ev) ".event")
     :walked "events from outside move its runs"
     :prop (list 'exists ['in (entry-type e)] (list `brun/env-takes? (str spec-ns) (str s) ev 'in depth (step-fns e) us))
     :explain (str "the spec says " ev " may arrive at " s ", but no run from a generated input takes it:"
                   " its guard never holds where a run gets to " s)}))

(defn env-laws
  "The laws of spec-ns's e's environment: g#deadlock where it has wait
  steps, and g:step:event per event."
  [spec-ns e gname depth]
  (when (env/env? e)
    (let [us (uses spec-ns e)]
      (vec (concat
             (when (seq (env/wait-steps e))
               [{:name (symbol (str gname "#deadlock"))
                 :oid (str "behaviour." gname ".deadlock")
                 :walked "events from outside move its runs"
                 :run-of {:spec spec-ns :depth depth :pattern :deadlock}
                 :prop (list 'forall ['in (entry-type e)] (list `brun/no-deadlock? (str spec-ns) 'in depth (step-fns e) us))
                 :explain (str "a run reaches a wait step (" (str/join ", " (sort (env/wait-steps e)))
                               ") where no event is enabled: it is deadlocked")}])
             (event-laws spec-ns e gname depth us))))))

(defn plan-lines
  "What the plan says of e's environment."
  [e gname]
  (when (env/env? e)
    (str "\n  environment"
         (when (env/reactive? e) "\n    its runs never end (:out is empty), as a TLA+ spec's do: each is searched, or sampled to :depth steps")
         (when (seq (env/wait-steps e))
           (str "\n    " gname "#deadlock  no run reaches a wait step where no event is enabled"))
         (apply str (for [[s ev t] (env/env-edges e)]
                      (str "\n    " gname ":" s ":" (name ev) "  some run takes " ev " at " s ", to " t)))
         "\n    each is checked per input by searching every state a run reaches, when every parameter is"
         " drawn from a small set and the states are few, else by runs sampled as quint's simulator does;"
         " tested, not proved")))
