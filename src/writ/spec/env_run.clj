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

  The search is new (quint leaves it to Apalache and TLC): a breadth-first
  walk of the states [step value monitor] from one input, each event with
  every value of its parameters, the steps' code run as it is.  It is
  complete when every parameter's set is small and the states are few;
  then a pattern's verdict on that input is decided, and a violation
  comes with the shortest run to it."
  (:require [writ.spec.env-graph :as env]
            [writ.spec.nondet :as nd]
            [writ.spec.temporal :as temporal]))

;; --- the spec's forms, as fns and sets ----------------------------------------------------------

(def ^:private compiled
  "[spec-ns form] -> its value, made once."
  (atom {}))

(defn eval-in
  "Form, of spec-ns, evaluated there once."
  [spec-ns form]
  (let [k [spec-ns form]]
    (if (contains? @compiled k)
      (get @compiled k)
      (let [v (binding [*ns* (the-ns spec-ns)] (eval form))]
        (swap! compiled assoc k v)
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
    (if (fn? s)
      (fn [v acc] (a-set! form (s v acc)))
      (a-set! form s))))

(defn- at
  "Set s as it is at value x with parameters acc drawn: s, or what it
  makes of them."
  [s x acc]
  (if (fn? s) (s x acc) s))

(defn- compiled-params [spec-ns ps]
  (vec (for [[k f] ps] [k (set-of spec-ns f)])))

(defn groups
  "The actions of the environment at step of e (env/groups-at), compiled
  in spec-ns: sets evaluated, :when and :by as fns."
  [spec-ns e step]
  (vec (for [{:keys [with events]} (env/groups-at e step)]
         {:with (compiled-params spec-ns with)
          :events (vec (for [ev events]
                         (cond-> (assoc ev :with (compiled-params spec-ns (:with ev)))
                           (:when ev) (assoc :when (eval-in spec-ns (:when ev)))
                           (:by ev) (assoc :by (eval-in spec-ns (:by ev))))))})))

(defn- fire
  "Event ev at value x with parameters p: {:event :to :with p :value x'},
  or false when its guard does not hold."
  [ev x p]
  (if (or (nil? (:when ev)) ((:when ev) x p))
    (cond-> {:event (:event ev) :to (:to ev) :value (if (:by ev) ((:by ev) x p) x)}
      (seq p) (assoc :with p))
    false))

;; --- choosing, as quint's simulator does -------------------------------------------------------

(defn- draw
  "nondet k = S.oneOf() for each [k S] of params in turn, at value x,
  then (body picks); undecided is set when some oneOf gave false without
  trying every value."
  [r x params acc body undecided]
  (if-let [[k s] (first params)]
    (let [ex (atom nil)
          res (nd/one-of r (at s x acc) #(draw r x (rest params) (assoc acc k %) body undecided) ex)]
      (when (and (false? res) (not @ex)) (reset! undecided true))
      res)
    (body acc)))

(defn- event-action [r x ev shared undecided]
  (fn [] (draw r x (:with ev) shared #(fire ev x %) undecided)))

(defn choose
  "One enabled action at a step whose environment is gs (groups), x the
  value there, code? whether the step has code (an action always
  enabled): {:step true}, an event {:event :to :with :value}, or {:none
  true :decided? b} when nothing is enabled, decided? when every pick
  was tried."
  [r gs x code?]
  (let [undecided (atom false)
        actions (concat
                  (when code? [(constantly {:step true})])
                  (mapcat (fn [{:keys [with events]}]
                            (if (seq with)
                              [(fn [] (draw r x with {}
                                            (fn [sp] (nd/action-any r (map #(event-action r x % sp undecided) events)))
                                            undecided))]
                              (map #(event-action r x % {} undecided) events)))
                          gs))
        res (nd/action-any r actions)]
    (if (false? res) {:none true :decided? (not @undecided)} res)))

;; --- every action, as a model checker takes them ----------------------------------------------

(def max-values
  "The most values a parameter's set may have for the search to take
  each: quint's retry threshold, the size it tries every value of."
  nd/retry-threshold)

(defn- every-value
  "Each map of params' values at value x, the parameters before them in
  base, or throws ::open when a set is infinite or past max-values."
  ([params] (every-value params nil {}))
  ([params x base]
   (reduce (fn [accs [k s]]
             (mapcat (fn [a]
                       (let [s (at s x a)
                             n (try (nd/cardinality s) (catch Throwable _ nil))]
                         (when-not (and n (<= n max-values))
                           (throw (ex-info (str "parameter " (name k) " is drawn from " (nd/shown s)
                                                (if n (str ", " n " values, more than " max-values) ", an infinite set"))
                                           {::open true})))
                         (for [v (nd/items s)] (assoc a k v))))
                     accs))
           [base] params)))

(defn enabled
  "Every event enabled at value x of a step whose environment is gs: each
  {:event :to :with :value}, once per values of its parameters."
  [gs x]
  (for [{:keys [with events]} gs
        sp (every-value with x {})
        ev events
        p (every-value (:with ev) x sp)
        :let [f (fire ev x p)]
        :when f]
    f))

;; --- the search ----------------------------------------------------------------------------------

(def max-states
  "The most states a search explores before it gives up and leaves the
  input to sampled runs."
  20000)

(defn- adv
  "Monitor st of pattern p (nil: no pattern) after position pos; pred a
  fn of a predicate and a value."
  [p pred st pos]
  (if-not p
    st
    (let [vals (into {} (for [id (temporal/pred-ids-at p pos)]
                          [id (boolean (pred (nth (:preds p) id) (:v pos)))]))]
      (temporal/step p st (temporal/truths p pos vals)))))

(defn- path-to
  "The positions of the run to node, from parents ({node [prev ps]})."
  [parents node start-ps]
  (loop [n node acc ()]
    (if-let [[prev ps] (get parents n)]
      (recur prev (concat ps acc))
      (vec (concat start-ps acc)))))

(defn- pending-loop
  "A loop of nodes, each one whose open window counts if the run stays
  there forever (leads-to, once), as [nodes-on-it]: what is left of the
  pending nodes once those with no pending successor are taken away,
  again and again, is a loop or leads to one."
  [p succs nodes]
  (let [pend (set (filter (fn [[_ _ st]] (and (not (:bad st)) (temporal/end-bad? p st))) nodes))
        core (loop [s pend]
               (let [s' (set (filter (fn [n] (some s (keys (get succs n)))) s))]
                 (if (= s' s) s (recur s'))))]
    (when (seq core)
      (loop [n (first (sort-by pr-str core)), seen []]
        (if-let [i (first (keep-indexed (fn [i m] (when (= m n) i)) seen))]
          (subvec seen i)
          (recur (first (sort-by pr-str (filter core (keys (get succs n))))) (conj seen n)))))))

(defn- violated
  "The violation of a search, ctx's, at node, ps the positions past it."
  [{:keys [start-ps]} parents node ps]
  {:verdict :violated :positions (into (path-to parents node start-ps) ps)})

(defn- verdict-at
  "The search's verdict at node [s v st], whose moves are ms, before
  any move from it: found, deadlocked, a run that ends badly; else nil."
  [{:keys [p goal wait? start-ps] :as ctx} {:keys [parents seen]} [s v st :as node] ms]
  (let [n (count seen)]
    (cond
      (and goal (not= :stuck ms) (goal s v ms))
      {:verdict :found :states n :positions (path-to parents node start-ps)}
      (= :stuck ms) nil
      (and (empty? ms) (wait? s) (not p) (not goal))
      (assoc (violated ctx parents node []) :deadlock s :states n)
      (and (empty? ms) p (temporal/end-bad? p st))
      (assoc (violated ctx parents node []) :states n :deadlock (when (wait? s) s)))))

(defn- bad-move
  "The positions of the first of steps ([ps to st']) that breaks the
  pattern p, a move that stays bad or ends the run with it bad."
  [p steps]
  (when p
    (first (for [[ps to st'] steps
                 :when (if to (:bad st') (temporal/end-bad? p st'))]
             ps))))

(defn- expanded
  "Search state sch after node's moves ms are taken, or a violation."
  [{:keys [p pred] :as ctx} {:keys [todo parents succs seen] :as sch} [_ _ st :as node] ms]
  (let [steps (for [{:keys [ps to]} ms] [ps to (reduce #(adv p pred %1 %2) st ps)])]
    (if-let [bad (bad-move p steps)]
      {:result (assoc (violated ctx parents node bad) :states (count seen))}
      (let [via (into {} (for [[ps to st'] steps :when to] [(conj (vec to) st') ps]))
            fresh (remove #(contains? parents %) (distinct (for [[_ to st'] steps :when to] (conj (vec to) st'))))]
        {:todo (into (pop todo) fresh)
         :parents (into parents (for [n fresh] [n [node (get via n)]]))
         :succs (assoc succs node via)
         :seen (into seen (map #(vec (take 2 %)) fresh))}))))

(defn- searched-all
  "The verdict once every state is seen: a loop that keeps leads-to or
  once waiting violates it, else it holds."
  [{:keys [p start-ps]} {:keys [parents succs seen]}]
  (if-let [cyc (and p (contains? #{:leads-to :once} (:kind p))
                    (pending-loop p succs (keys parents)))]
    (let [pre (path-to parents (first cyc) start-ps)
          loop-ps (vec (mapcat (fn [[a b]] (get-in succs [a b]))
                               (partition 2 1 (conj cyc (first cyc)))))]
      ;; the run: to the loop's first state, then round it forever
      {:verdict :violated :states (count seen) :positions (into pre loop-ps) :loop (count pre)})
    {:verdict :holds :states (count seen)}))

(defn- explore
  "Search from search state sch (:todo :parents :succs :seen) to the end."
  [{:keys [moves cap] :as ctx} sch]
  (loop [sch sch]
    (if-let [[s v :as node] (peek (:todo sch))]
      (let [ms (moves s v)]
        (if (> (count (:seen sch)) cap)
          {:verdict :open :why (str "more than " cap " states")}
          (if-let [r (verdict-at ctx sch node ms)]
            r
            (if (= :stuck ms)
              (recur (update sch :todo pop))
              (let [nxt (expanded ctx sch node ms)]
                (or (:result nxt) (recur nxt)))))))
      (searched-all ctx sch))))

(defn search
  "Every state a run reaches from x, breadth first: {:entry step, :moves
  (fn [step x] [{:ps [position ..] :to [step' x'] | nil}] or :stuck),
  :wait? (fn [step]) , :p pattern or nil, :pred, :max-states}.  Returns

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
  {:verdict :found}."
  [{:keys [entry p pred x] :or {pred (constantly false)} :as opts}]
  (let [start-ps [{:kind :step :step entry :v x}]
        ctx (assoc opts :pred pred :start-ps start-ps :cap (or (:max-states opts) max-states))
        st0 (reduce #(adv p pred %1 %2) (when p (temporal/init p)) start-ps)
        node [entry x st0]]
    (if (and p (:bad st0))
      {:verdict :violated :states 1 :positions start-ps}
      (try
        (explore ctx {:todo (conj clojure.lang.PersistentQueue/EMPTY node) :parents {node nil}
                      :succs {} :seen #{[entry x]}})
        (catch clojure.lang.ExceptionInfo ex
          (if (::open (ex-data ex))
            {:verdict :open :why (ex-message ex)}
            (throw ex)))))))

;; --- a recorded event ----------------------------------------------------------------------

(defn- member? [s v x p]
  (let [s (at s x p)]
    (case s
      Int (integer? v)
      Nat (and (integer? v) (not (neg? v)))
      (boolean (some #(= v %) (nd/items s))))))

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
