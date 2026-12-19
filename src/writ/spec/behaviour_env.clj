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

(defn branch-event
  "Why what reaches join j is sampled from runs: an event of e's environment arrives at a
  step of a branch of the `all` that starts it (the first by name), so what the branch
  passes on is more than its code's; nil when none does."
  [e j]
  (when-let [{:keys [branches]} (bgraph/fork-of e j)]
    (let [graph (into {} (:behaviour-graph e))
          on (set (mapcat #(:steps (bgraph/region graph (first %))) branches))]
      (when-let [s (first (filter on (sort-by str (env/env-steps e))))]
        (str "an event from outside arrives at `" s "`, a step of a branch it joins, so what"
             " reaches it is sampled from runs")))))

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

(defn- interval-call?
  "Is form (writ.spec.nondet/interval lo hi)?"
  [form]
  (and (seq? form) (= 'writ.spec.nondet/interval (first form)) (= 3 (count form))))

(defn- interval-fn?
  "Is form (fn [v] (writ.spec.nondet/interval lo hi)), or (fn [v params] ..): a set of the
  state that is an interval between two terms of it?"
  [form]
  (and (seq? form) (= 'fn (first form)) (vector? (second form)) (<= 1 (count (second form)) 2)
       (= 3 (count form)) (interval-call? (nth form 2))))

(defn- lifted?
  "Is a parameter drawn from set form f an input of its obligation's law, not ranged over by
  every?: drawn from Int or Nat, or from an interval, between constants or between terms
  of the state."
  [f]
  (or (unbounded? f) (interval-call? f) (interval-fn? f)))

(defn unbounded-binders
  "The binders, [p__k Int ..], of env transition tr's parameters drawn from Int or Nat, or,
  intervals?, from an interval: an obligation ranges over them as inputs of its law, each
  any integer (or natural), where transition-form leaves them free (and, for an interval,
  says what follows only of those between its bounds)."
  ([tr] (unbounded-binders tr false))
  ([tr intervals?]
   (vec (mapcat (fn [[k f]]
                  (cond (unbounded? f) [(symbol (str "p__" (name k))) f]
                        (and intervals? (lifted? f)) [(symbol (str "p__" (name k))) 'Int]))
                (:with tr)))))

(defn transition-unstated
  "Why env transition tr cannot be stated as an obligation, or nil: a
  parameter drawn from an infinite set.  An event over the vars is stated
  as a step over them is: its guard and effect run with the vars set, and
  the vars read after."
  [_e tr]
  (some (fn [[k f]] (when (unbounded? f)
                      (str "event " (:o tr) " at `" (:from tr) "` draws " (name k) " from " f
                           ", an infinite set, so its obligation cannot range over every value of it")))
        (:with tr)))

(defn- nondet-interval?
  "Does symbol h name writ.spec.nondet/interval in spec-ns: bare, as a :with's set binds it
  (env-run/with-sets), or resolved there?"
  [spec-ns h]
  (and (symbol? h)
       (or (= 'interval h)
           (= #'writ.spec.nondet/interval (try (ns-resolve (symbol spec-ns) h) (catch Throwable _ nil))))))

(defn- qualified-interval
  "Set form f with an interval it makes, of the state or not, written
  (writ.spec.nondet/interval lo hi), however spec-ns names it; f when it makes none."
  [spec-ns f]
  (let [q (fn [c] (if (and (seq? c) (= 3 (count c)) (nondet-interval? spec-ns (first c)))
                    (cons 'writ.spec.nondet/interval (rest c))
                    c))]
    (if (and (seq? f) (= 'fn (first f)) (vector? (second f)) (= 3 (count f)))
      (list 'fn (second f) (q (nth f 2)))
      (q f))))

(def max-literal-items
  "The most items a constant interval is written out with: past them it stays the
  interval, which no law could range over item by item."
  4096)

(def obligation-literal-items
  "The most items a constant interval is written out with in an inductive invariant's
  obligation (writ.spec.behaviour-induction), whose law binds the parameter as an Int
  between the interval's bounds past them: one case per item multiplies the prover's work
  by the interval's size (writ-c7d.140, ERC20's amounts from 0 to 100)."
  16)

(defn resolved-sets
  "Env transition tr with each parameter's set that is a constant written as the literal
  vector of its items, in the order the search draws them, so a law over it reads no set
  of writ's (neither the prover nor the kernel models writ's sets); a set that depends on
  the state, or Int or Nat, is kept, an interval written (writ.spec.nondet/interval lo hi),
  and a constant interval past max-items (max-literal-items) is too."
  ([spec-ns tr] (resolved-sets spec-ns tr max-literal-items))
  ([spec-ns tr max-items]
  (if (= :env (:kind tr))
    (update tr :with (fn [ps] (mapv (fn [[k f]]
                                      (let [s (try (env-run/set-of (symbol spec-ns) f) (catch Throwable _ nil))]
                                        (cond
                                          (and s (map? s) (:writ.set/interval s) (< max-items (nd/cardinality s)))
                                          [k (cons 'writ.spec.nondet/interval (:writ.set/interval s))]
                                          (and s (not (fn? s)) (not (contains? '#{Int Nat} s)))
                                          [k (list 'quote (vec (nd/items s)))]
                                          :else [k (qualified-interval spec-ns f)])))
                                    ps)))
    tr)))

(def ^:private coll-makers
  "The clojure.core fns whose value is always a Clojure collection, or nil, and never a map:
  what they make, drawn from, is its items, as writ.spec.nondet/items takes them."
  '#{set hash-set sorted-set vec vector keys vals filter filterv remove map mapv range distinct
     sort sort-by concat disj})

(defn- plain-coll-fn?
  "Is f a (fn [..] body) whose value is always a Clojure collection that is no map: a set,
  vector or seq literal, or a call of one of coll-makers?"
  [f]
  (and (seq? f) (= 'fn (first f)) (vector? (second f)) (= 3 (count f))
       (let [b (nth f 2)]
         (or (set? b) (vector? b)
             (and (seq? b) (symbol? (first b))
                  (contains? #{nil "clojure.core"} (namespace (first b)))
                  (contains? coll-makers (symbol (name (first b)))))))))

(defn items-form
  "The form of the items a :with's set s, at value x with drawn the parameters drawn
  before it, is drawn from, for a law to range over: a set given as the literal of its
  items is its items; a set the state makes as a Clojure collection is that collection,
  which every? and some read as they read its items in writ.spec.nondet's order; any other
  is writ.spec.nondet/items of it."
  [s x drawn]
  (cond (and (seq? s) (= 'quote (first s))) s
        (plain-coll-fn? s) (list s x drawn)
        :else (let [s (if (and (seq? s) (= 'fn (first s))) (list s x drawn) s)]
                (list 'writ.spec.nondet/items (list 'writ.spec.env-run/with-sets s)))))

(defn applied
  "Guard or effect f, (fn [v params] body), applied to x and the parameters m: the call,
  or, inline?, the let that binds its parameters, which the kernel's state passing reads
  where it refuses a fn literal over the vars."
  [f x m inline?]
  (if (and inline? (seq? f) (= 'fn (first f)) (vector? (second f)) (= 2 (count (second f))) (= 3 (count f)))
    (let [[a b] (second f)] (list 'let [a x b m] (nth f 2)))
    (list f x m)))

(defn transition-form
  "The body of env transition tr's obligation from value x: for every
  value of its parameters, drawn in turn, where its guard holds, what its
  :by makes of x meets arrival, a fn of the form of the value after it.
  A parameter drawn from Int or Nat is left free, p__k, for the law to bind
  (unbounded-binders); opts :intervals, one drawn from an interval too, what
  follows said only of the values between its bounds.
  opts :state, for a spec with vars, a fn of a form that sets the vars
  around it: each value of the parameters is then tried from the state the
  transition starts in, its guard and effect read inline, not as fns."
  ([tr x arrival] (transition-form tr x arrival nil))
  ([tr x arrival {:keys [state intervals]}]
  (let [m (into {} (for [[k] (:with tr)] [k (symbol (str "p__" (name k)))]))
        inline? (some? state)
        after (if (:by tr) (applied (:by tr) x m inline?) x)
        body (list 'let ['in__1 after] (arrival 'in__1))
        body (if (:when tr) (list '=> (applied (:when tr) x m inline?) body) body)
        body (if state (state body) body)]
    (reduce (fn [inner [k f]]
              (let [drawn (into {} (for [[k'] (take-while #(not= k (first %)) (:with tr))] [k' (get m k')]))
                    p (get m k)]
                (cond
                  (unbounded? f) inner
                  (and intervals (interval-call? f)) (list '=> (list '<= (nth f 1) p (nth f 2)) inner)
                  (and intervals (interval-fn? f))
                  (let [[_ args [_ lo hi]] f]
                    (list '=> (list 'let (vec (interleave args [x drawn])) (list '<= lo p hi)) inner))
                  :else (list 'every? (list 'fn [p] inner) (items-form f x drawn)))))
            body (reverse (:with tr))))))
