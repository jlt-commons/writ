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
            [writ.spec.calls :refer [reachable]]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-route :refer [entry-type]]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.env-graph :as env]
            [writ.spec.env-run :as env-run]
            [writ.spec.nondet :as nd]))

(defn uses
  "The target's fns e's events call, as a vector of the qualified names:
  a law over the environment hands them to the fn that runs it, so it
  says what those fns do."
  [spec-ns e]
  (vec (sort (env/target-fns spec-ns e))))

(defn env-reached
  "The steps an event of e's environment leads to, and every step after
  them: what reaches them is more than the paths of the code's edges."
  [e]
  (let [es (bgraph/edge-list e)]
    (set (for [[_ _ t] (env/env-edges e) :when (symbol? t), x (cons t (reachable es t))] x))))

(defn set-errors
  "A :with of spec-ns's e that draws from no set: quint's NondetChecker
  asks the same of `nondet` (QNT204, its value must be a oneOf).  A set
  that depends on the state is checked when it is drawn from."
  [spec-ns e]
  (vec (for [{:keys [from events with]} (env/ons e)
             [where ps] (cons ["the `on`" with] (for [[ev spec] events] [(str "event " ev) (:with spec)]))
             [k f] ps
             :let [err (try (env-run/set-of spec-ns f) nil
                            (catch Throwable x (ex-message x)))]
             :when err]
         (str "`on " (pr-str from) "`, " where ", parameter " (name k) ": " err))))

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

;; --- events as transitions of an inductive invariant ------------------------------------------

(defn transitions
  "Each event of e as a transition of an inductive invariant
  (writ.spec.behaviour-induction): {:id \"step:event\" :from :o :to :kind
  :env :with [[k set] ..] :when :by}, its parameters the `on`'s shared
  ones, then its own."
  [e]
  (vec (for [s (map first (:behaviour-graph e))
             {:keys [with events]} (env/groups-at e s)
             {:keys [event to] :as ev} events
             :when (or (symbol? to) (keyword? to))]
         {:id (str s ":" (name event)) :from s :o event :to to :kind :env
          :with (vec (concat with (:with ev))) :when (:when ev) :by (:by ev)})))

(defn edge?
  "Is the edge (from, o) of e's graph an event's, not its code's?"
  [e from o]
  (boolean (some (fn [[s ev]] (and (= s from) (= ev o))) (env/env-edges e))))

(defn- unbounded? [form] (contains? '#{Int Nat} form))

(defn transition-unstated
  "Why env transition tr cannot be stated as an obligation, or nil: a
  parameter drawn from an infinite set, or vars the event's guard and
  effect do not see."
  [e tr]
  (or (some (fn [[k f]] (when (unbounded? f)
                          (str "event " (:o tr) " at `" (:from tr) "` draws " (name k) " from " f
                               ", an infinite set, so its obligation cannot range over every value of it")))
            (:with tr))
      (when (seq (:behaviour-vars e))
        (str "event " (:o tr) " at `" (:from tr) "` is a transition of a spec with vars, and events over vars are not built"))))

(defn resolved-sets
  "Env transition tr with each parameter's set that is a constant written as the literal
  vector of its items, in the order the search draws them, so a law over it reads no set
  of writ's (neither the prover nor the kernel models writ's sets); a set that depends on
  the state, or Int or Nat, is kept."
  [spec-ns tr]
  (if (= :env (:kind tr))
    (update tr :with (fn [ps] (mapv (fn [[k f]]
                                      (let [s (try (env-run/set-of (symbol spec-ns) f) (catch Throwable _ nil))]
                                        (if (and s (not (fn? s)) (not (contains? '#{Int Nat} s)))
                                          [k (list 'quote (vec (nd/items s)))]
                                          [k f])))
                                    ps)))
    tr))

(defn transition-form
  "The body of env transition tr's obligation from value x: for every
  value of its parameters, drawn in turn, where its guard holds, what its
  :by makes of x meets arrival, a fn of the form of the value after it."
  [tr x arrival]
  (let [m (into {} (for [[k] (:with tr)] [k (symbol (str "p__" (name k)))]))
        after (if (:by tr) (list (:by tr) x m) x)
        body (list 'let ['in__1 after] (arrival 'in__1))
        body (if (:when tr) (list '=> (list (:when tr) x m) body) body)]
    (reduce (fn [inner [k f]]
              (let [drawn (into {} (for [[k'] (take-while #(not= k (first %)) (:with tr))] [k' (get m k')]))
                    s (if (and (seq? f) (= 'fn (first f))) (list f x drawn) f)]
                (list 'every? (list 'fn [(get m k)] inner)
                      ;; a set given as the literal of its items is its items
                      (if (and (seq? s) (= 'quote (first s)))
                        s
                        (list 'writ.spec.nondet/items (list 'writ.spec.env-run/with-sets s))))))
            body (reverse (:with tr)))))
