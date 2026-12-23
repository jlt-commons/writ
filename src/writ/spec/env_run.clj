(ns writ.spec.env-run
  "Running a behaviour spec's environment: which actions are enabled at a
  step, choosing one as quint's simulator does, every one as a model
  checker does, and the search of every state a run can reach from an
  input, for a pattern or for a deadlock.

  The choice is quint's (Apache-2.0, Copyright 2022 Informal Systems),
  translated: an `on`'s events are actions, a shared :with is `nondet p
  = S.oneOf()` around `any { .. }` (evaluator/src/nondet.rs, builtins.rs
  actionAny, by writ.spec.nondet), an event's own :with a nondet inside
  it, and its :when the guard that makes the action false.  The step's
  own code is one more action, always enabled.  quint's simulator ends a
  run whose step is not enabled and says nothing (simulator.rs: it may
  be bad luck in the picks); here that is a deadlock only when every
  pick was tried (each set below nondet.rs's retry threshold), else the
  run is stuck, and says so.

  The search (writ.spec.state-search) is a breadth-first walk of the
  states [step value monitor] from one input, each event with every value
  of its parameters, the steps' code run as it is.  It is complete when
  every parameter's set is small and the states are few; then a pattern's
  verdict on that input is decided, and a violation comes with the
  shortest run to it."
  (:require [writ.spec.check-scope :as scope]
            [writ.spec.env-graph :as env]
            [writ.spec.nondet :as nd]
            [writ.spec.state-search :as ss]
            [writ.spec.temporal :as temporal]
            [writ.spec.vars :as vars]))

;; --- the spec's forms, as fns and sets ----------------------------------------------------------

(def ^:private compiled
  "[spec-ns form] -> its value, made once, outside a check."
  (atom {}))

(defn- compiled-cache
  "The cache of compiled forms: the running check's own, so a check sees the spec and its
  target as they are loaded now (a set a form computes from a var is a value, and a fn
  compiled before its namespace was reloaded may hold the old one), else the process's."
  []
  (or (scope/cache ::compiled {}) compiled))

(defn eval-in
  "Form, of spec-ns, evaluated there once (once per check, within one)."
  [spec-ns form]
  (let [k [spec-ns form]
        c (compiled-cache)]
    (if (contains? @c k)
      (get @c k)
      (let [v (binding [*ns* (the-ns spec-ns)] (eval form))]
        (swap! c assoc k v)
        v))))

(def ^:private set-names
  "The names a :with's set may use."
  '[interval writ.spec.nondet/interval cross writ.spec.nondet/cross powerset writ.spec.nondet/powerset
    maps-of writ.spec.nondet/maps-of Int (quote Int) Nat (quote Nat)])

(defn- a-set! [form s]
  (when-not (nd/set-form? s)
    (throw (ex-info (str "a :with draws from a set, " (pr-str form) " is " (pr-str s)) {:writ/env-set form})))
  s)

(defn set-of
  "The set :with form of spec-ns draws from; throws when it is no set.  A
  (fn [v params] ...) is a set that depends on the state, quint's `nondet
  x = f(state).oneOf()`: a fn of the value and the parameters drawn
  before it, whose result is checked when it is drawn from."
  [spec-ns form]
  (let [s (eval-in spec-ns (list 'let set-names form))]
    (cond
      ;; a named fn is no set, and is not called as one of the state: the macro makes a
      ;; (fn [v] ..) form a fn of the value and the parameters, never a name
      (and (fn? s) (symbol? form))
      (throw (ex-info (str "a :with draws from a set, " form " is a fn: a set the state gives is"
                           " written (fn [v] (" form " v))")
                      {:writ/env-set form}))
      (fn? s) (fn [v acc] (a-set! form (s v acc)))
      :else (a-set! form s))))

(defn- at
  "Set s as it is at value x with parameters acc drawn: s, or what it
  makes of them."
  [s x acc]
  (if (fn? s) (s x acc) s))

(defn- compiled-params [spec-ns ps]
  (vec (for [[k f] ps] [k (set-of spec-ns f)])))

(declare max-values)

(defn groups
  "The actions of the environment at step of e (env/groups-at), compiled
  in spec-ns: sets evaluated, :when and :by as fns, and :max-values, the
  most values a parameter's set may have for the search to take each:
  the spec's `model-check` :max-values, else max-values."
  [spec-ns e step]
  (vec (for [{:keys [with events]} (env/groups-at e step)]
         {:with (compiled-params spec-ns with)
          :max-values (or (:max-values (last (:behaviour-model-checks e))) max-values)
          :events (vec (for [ev events]
                         (cond-> (assoc ev :with (compiled-params spec-ns (:with ev)))
                           (:when ev) (assoc :when (eval-in spec-ns (:when ev)))
                           (:by ev) (assoc :by (eval-in spec-ns (:by ev))))))})))

(defn- fire
  "Event ev at value x with parameters p: {:event :to :with p :value x'},
  or false when its guard does not hold."
  [ev x p]
  ;; a guard tried is a heartbeat of a search's budget
  (ss/spend!)
  (if (or (nil? (:when ev)) ((:when ev) x p))
    (cond-> {:event (:event ev) :to (:to ev) :value (if (:by ev) ((:by ev) x p) x)}
      (seq p) (assoc :with p))
    false))

;; --- choosing, as quint's simulator does -------------------------------------------------------

(def ^:dynamic *witness-draws*
  "While true, a draw from a set too large to retry that quint's pick left not enabled
  tries the set's candidates (writ.spec.nondet/candidates) at the state too, in an order
  the generator shuffles: a law that some run takes an event finds one whose parameters
  are drawn from 0..2^256-1 and must be small, or must be a value of the state.  Each is a
  member of the set, so a run that takes it is a run of the spec."
  false)

(def ^:private max-candidates
  "The most candidates a draw tries, past quint's pick."
  64)

(defn- draw
  "nondet k = S.oneOf() for each [k S] of params in turn, at value x,
  then (body picks); undecided is set when some oneOf gave false without
  trying every value."
  [r x params acc body undecided]
  (if-let [[k s] (first params)]
    (let [ex (atom nil)
          s (at s x acc)
          f #(draw r x (rest params) (assoc acc k %) body undecided)
          res (nd/one-of r s f ex)
          res (if (and *witness-draws* (false? res) (not @ex))
                (let [cs (nd/candidates s [x acc])]
                  (or (some #(let [v (f (nth cs %))] (when-not (false? v) v))
                            (take max-candidates (nd/shuffled r (count cs))))
                      false))
                res)]
      (when (and (false? res) (not @ex)) (reset! undecided true))
      res)
    (body acc)))

(defn- event-action [r x ev shared undecided]
  (fn [] (draw r x (:with ev) shared #(fire ev x %) undecided)))

(defn choose
  "One enabled action at a step whose environment is gs (groups), x the
  value there, code? whether the step has code (an action always
  enabled), agents the agent vars with an action pending (each one
  enabled): {:step true}, {:agent var}, an event {:event :to :with
  :value}, or {:none true :decided? b} when nothing is enabled, decided?
  when every pick was tried."
  ([r gs x code?] (choose r gs x code? []))
  ([r gs x code? agents]
  (let [undecided (atom false)
        actions (concat
                  (when code? [(constantly {:step true})])
                  ;; an agent with an action pending may run it: {:agent var}
                  (map (fn [a] (constantly {:agent a})) agents)
                  (mapcat (fn [{:keys [with events]}]
                            (if (seq with)
                              [(fn [] (draw r x with {}
                                            (fn [sp] (nd/action-any r (map #(event-action r x % sp undecided) events)))
                                            undecided))]
                              (map #(event-action r x % {} undecided) events)))
                          gs))
        res (nd/action-any r actions)]
    (if (false? res) {:none true :decided? (not @undecided)} res))))

;; --- every action, as a model checker takes them ----------------------------------------------

(def max-values
  "The most values a parameter's set may have for the search to take
  each, unless the spec's `model-check` gives :max-values: quint's retry
  threshold, the size it tries every value of."
  nd/retry-threshold)

(defn- items-of
  "The items of set s, parameter k's, or throws ::open when s is infinite or has more
  than cap items.  cache, a volatile map of each set met to its items: a parameter drawn
  from the same set for each value of the one before it (j from (range n) for each i) has
  its items counted and sorted once."
  [cache cap k s]
  (or (get @cache s)
      (let [n (try (nd/cardinality s) (catch Throwable _ nil))
            cap (or cap max-values)]
        (when-not (and n (<= n cap))
          (throw (ex-info (str "parameter " (name k) " is drawn from " (nd/shown s)
                               (if n (str ", " n " values, more than " cap) ", an infinite set"))
                          {::open true})))
        (let [xs (vec (nd/items s))]
          (vswap! cache assoc s xs)
          xs))))

(defn- every-value
  "Each map of params' values at value x, the parameters before them in
  base, or throws ::open when a set is infinite or has more than cap items."
  ([params x base cap]
   (let [cache (volatile! {})]
     (reduce (fn [accs [k s]]
               (into [] (mapcat (fn [a] (map #(assoc a k %) (items-of cache cap k (at s x a)))))
                     accs))
             [base] params))))

(defn- set-vars!
  "Set the vars refs to their values in vs ({:name value})."
  [refs vs]
  (doseq [r refs] (vars/set-var! r (get vs (keyword (name (symbol r)))))))

(defn- vars-fire
  "Event ev at value x with parameters p, the vars refs set to vs (a map by name) as its
  guard and effect run: {:event :to :with :value :vars vs'}, vs' the vars its :by left, or
  false when its guard does not hold.  A guard is a view of the state: one that changes a
  var throws."
  [refs vs ev x p]
  (ss/spend!)
  (set-vars! refs vs)
  (let [ok (or (nil? (:when ev)) ((:when ev) x p))]
    (when (not= vs (vars/values-of refs))
      (throw (ex-info (str "the guard of event " (:event ev) " changes the vars; a guard may read them, not update them")
                      {::guard-updates (:event ev)})))
    (if ok
      (let [v (if (:by ev) ((:by ev) x p) x)]
        (cond-> {:event (:event ev) :to (:to ev) :value v :vars (vars/values-of refs)}
          (seq p) (assoc :with p)))
      false)))

(defn enabled
  "Every event enabled at value x of a step whose environment is gs: each
  {:event :to :with :value}, once per values of its parameters.  With the vars refs and
  their values vs ({:name value}), the vars are set to vs as each event's sets, guard and
  effect run, and put back after; each event comes with :vars, the vars as its :by left
  them (as they were, without one)."
  ([gs x]
   ;; reduced, not a lazy for: a state of a ring of n nodes tries n*n parameters
   (persistent!
     (reduce (fn [out {:keys [with events] cap :max-values}]
               (reduce (fn [out sp]
                         (reduce (fn [out ev]
                                   (reduce (fn [out p] (if-let [f (fire ev x p)] (conj! out f) out))
                                           out (every-value (:with ev) x sp cap)))
                                 out events))
                       out (every-value with x {} cap)))
             (transient []) gs)))
  ([gs x refs vs]
   (if (empty? refs)
     (map #(assoc % :vars vs) (enabled gs x))
     (vars/with-vars* (mapv (fn [r] [r (get vs (keyword (name (symbol r))))]) refs)
                      (fn []
                        ;; each set drawn from with the vars as the state has them, not as
                        ;; an event before it left them
                        (doall
                          (for [{:keys [with events] cap :max-values} gs
                                sp (do (set-vars! refs vs) (vec (every-value with x {} cap)))
                                ev events
                                p (do (set-vars! refs vs) (vec (every-value (:with ev) x sp cap)))
                                :let [f (vars-fire refs vs ev x p)]
                                :when f]
                            f)))))))

;; --- the search ----------------------------------------------------------------------------------

(def max-states
  "The most states a search explores before it gives up and leaves the
  input to sampled runs."
  ss/max-states)

(defn- adv
  "Monitor st of pattern p after position pos; pred a fn of a predicate
  and a value."
  [p pred st pos]
  (let [vals (into {} (for [id (temporal/pred-ids-at p pos)]
                        [id (boolean (pred (nth (:preds p) id) (:v pos)))]))]
    (temporal/step p st (temporal/truths p pos vals))))

(defn search
  "Every state a run reaches from x, breadth first (writ.spec.state-search):
  {:entry step, :moves (fn [step x] [{:ps [position ..] :to [step x'] | nil}]
  or :stuck), :wait? (fn [step]) , :p pattern or nil, :pred, :max-states}.
  Returns

    {:verdict :holds :states n}
    {:verdict :violated :states n :positions [..] :loop i? :deadlock s?}
    {:verdict :open :why msg}           the search could not finish

  With a pattern, a run that ends (an outcome of the spec, or a step
  where nothing is enabled, which stays there forever) is judged by
  end-bad?, a violation found as soon as the monitor is bad, and, for
  leads-to and once, a loop the run may stay in with the window open is
  a lasso that violates it.  With none, a reachable wait step where
  nothing is enabled is the violation: a deadlock.  With :goal, a fn of a
  step, its value and its moves, the first state it holds of is
  {:verdict :found}.  The model checker's options (:starts, :constraint,
  :max-steps, :key, :graph?) pass through to writ.spec.state-search."
  [{:keys [p pred] :or {pred (constantly false)} :as opts}]
  (ss/search (cond-> opts
               p (assoc :init-st (temporal/init p)
                        :advance #(adv p pred %1 %2)
                        :bad? :bad
                        :end-bad? #(temporal/end-bad? p %)
                        :pending? #(and (not (:bad %)) (temporal/end-bad? p %))))))

;; --- a recorded event ----------------------------------------------------------------------

(defn- member? [s v x p]
  (nd/member? (at s x p) v))

(defn event-at
  "[group event] of event ev among groups gs (groups), or nil."
  [gs ev]
  (first (for [g gs, spec (:events g) :when (= ev (:event spec))] [g spec])))

(defn drawn-problem
  "Why event spec of group g at step s cannot come with parameters p at
  value x: a parameter not drawn from its set, or its guard false; nil
  when it can."
  [g spec s x p]
  (let [ev (:event spec)]
    (or (first (for [[k st] (concat (:with g) (:with spec))
                     :when (not (and (contains? p k) (try (member? st (get p k) x p) (catch Throwable _ false))))]
                 (str ev " at " s " has " k " " (pr-str (get p k)) ", which is not drawn from its set")))
        (when-not (or (nil? (:when spec)) (try ((:when spec) x p) (catch Throwable _ false)))
          (str ev " came at " s " given " (pr-str x) ", where its guard does not hold")))))

(defn- made-problem
  "Why event spec at s, given x with p, did not pass on v: what its :by
  makes is not v; nil when it is."
  [spec s x p v]
  (let [want (try (if (:by spec) ((:by spec) x p) x) (catch Throwable t {::threw (ex-message t)}))]
    (when (not= want v)
      (str (:event spec) " at " s " given " (pr-str x) " passes on " (pr-str v) ", but the spec's `on` makes "
           (pr-str want)))))

(defn recorded-problem
  "What is wrong with the event at outcome position out (:step :outcome
  :with, :v when the run keeps it) of a run of e (of spec-ns), the step
  entered at position in (:v when kept, or nil): nil when the spec's
  `on` has it there, its parameters are drawn from their sets, its guard
  holds, and what its :by makes is what the run passed on."
  [spec-ns e in out]
  (let [s (:step out), ev (:outcome out), p (or (:with out) {})
        gs (groups spec-ns e s)
        [g spec] (event-at gs ev)]
    (cond
      (nil? spec) (str ev " is no event from outside at " s
                       (when-let [evs (seq (map :event (mapcat :events gs)))] (str ", whose events are " (vec evs))))
      (not (contains? in :v)) nil
      :else (or (drawn-problem g spec s (:v in) p)
                (when (contains? out :v) (made-problem spec s (:v in) p (:v out)))))))

(defmacro with-sets
  "Form s, a :with's set, with the names a set may use bound: interval,
  cross, powerset, maps-of."
  [s]
  `(let ~(vec (take 8 set-names)) ~s))
