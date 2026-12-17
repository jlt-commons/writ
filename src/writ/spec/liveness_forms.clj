(ns writ.spec.liveness-forms
  "The forms of a behaviour spec's liveness, read as data: `fair`, an `on` event's
  :fair, and `temporal` properties.  Pure; writ.spec.liveness checks them.

  Fairness is TLA+'s, as quint's lean/Quint/Temporal.lean has it (Apache-2.0, Copyright
  2022 Informal Systems): `(fair :weak a)` is WF_v(a), `◇□ ENABLED ⟨a⟩_v → □◇ ⟨a⟩_v`,
  `(fair :strong a)` SF_v(a), `□◇` on the left, where ⟨a⟩_v is a step of a that changes
  the state (the position and the value).  An action a is

    step            the step's code, at that step
    :event          the event, at every step an `on` gives it
    [step :event]   the event at that step
    [step :event {p v ..}]  the event at that step drawn with these values of its
                    parameters (quint's `A(v).weakFair`, one fairness per value)
    (or a ...)      one action, the disjunction of them

  A property is a formula over states, each a step entered with a value or an outcome in
  :out a run ended in (which then stutters forever):

    (eventually p)            ◇p, on every fair behaviour
    (leads-to p q)            p ↝ q, □(p → ◇q)
    (infinitely-often p)      □◇p, also written (always (eventually p))
    (always p)                □p, an invariant, where p may say (enabled a)
    (always (=> p (always q)))  □(p → □q): once p, q from then on (stability)
    (eventually (always p))   ◇□p (persistence)
    (leads-to R q)            □(R → ◇q), R (infinitely-often r) or an (and ..) of them:
                              whenever from then on each r recurs, q follows

  and p a state predicate: a step (the run is there), an outcome in :out (it ended there),
  (fn [v] ...) of the value, (e pred), (or p ..), (and p ..), (not p), or (enabled a).  A
  formula about steps, as quint's `next`, `orKeep` or `mustChange`, is not one of them:
  quint refuses them too, but as fairness and `enabled`; writ states [][A]_v, a formula
  about every step, as (always-action A :keep v) (writ.spec.action), and □◇⟨A⟩_v, a step
  of A that changes v infinitely often, as (infinitely-often (must-change A v))
  (writ.spec.action-live)."
  (:require [writ.spec.action :as action]
            [writ.spec.action-live :as action-live]))

(def kinds #{:weak :strong})

(defn- fn-form? [x] (and (seq? x) (contains? '#{fn fn*} (first x))))

(defn parse-action
  "Action form a as data: {:step s}, {:event ev}, {:event ev :at s}, {:event ev :at s
  :with {param value}} or {:or [..]};
  throws ex-info with ::bad on any other form."
  [a]
  (cond
    (simple-symbol? a) {:step a}
    (and (keyword? a) (nil? (namespace a))) {:event a}
    (and (vector? a) (= 2 (count a)) (simple-symbol? (first a)) (keyword? (second a)))
    {:event (second a) :at (first a)}
    (and (vector? a) (= 3 (count a)) (simple-symbol? (first a)) (keyword? (second a)) (map? (nth a 2)) (seq (nth a 2)))
    {:event (second a) :at (first a) :with (nth a 2)}
    (and (seq? a) (= 'or (first a)) (next a)) {:or (mapv parse-action (rest a))}
    :else (throw (ex-info (str (pr-str a) " is no action: a step (its code), an :event, [step :event], [step :event {param value}] or (or a ..)")
                          {::bad a}))))

(defn parse-fair
  "The registration of (fair kind a): {:kind :action :form}."
  [kind a]
  (when-not (contains? kinds kind)
    (throw (ex-info (str "`fair` takes :weak or :strong, then an action, had " (pr-str kind)) {::bad kind})))
  {:kind kind :action (parse-action a) :form a})

(defn- bad! [form x why]
  (throw (ex-info (str "`" (pr-str form) "`: " (pr-str x) " " why) {::bad x})))

(declare parse-pred)

(defn- parse-compound
  "Compound state predicate x of property form, or nil when x is none."
  [form x]
  (let [[h a] (when (seq? x) x)
        n (when (seq? x) (count x))]
    (cond
      (not (seq? x)) nil
      (and (= 'or h) (> n 1)) {:or (mapv #(parse-pred form %) (rest x))}
      (and (= 'and h) (> n 1)) {:and (mapv #(parse-pred form %) (rest x))}
      (not= 2 n) nil
      (= 'not h) {:not (parse-pred form a)}
      (= 'enabled h) {:enabled (try (parse-action a) (catch clojure.lang.ExceptionInfo ex (bad! form a (ex-message ex))))}
      (or (fn-form? a) (symbol? a)) {:pred a :of (parse-pred form h)})))

(defn parse-pred
  "State predicate form x of property form as data: {:step s}, {:out o}, {:pred f},
  {:pred f :of p}, {:or [..]}, {:and [..]}, {:not p} or {:enabled action}."
  [form x]
  (cond
    (simple-symbol? x) {:step x}
    (and (keyword? x) (nil? (namespace x))) {:out x}
    (keyword? x) (bad! form x "is a step's outcome, a step from one state to the next; a property is over states")
    (fn-form? x) {:pred x}
    :else (or (parse-compound form x)
              (bad! form x "is no state predicate: a step, an outcome in :out, (fn [v] ..), (e pred), (or ..), (and ..), (not ..) or (enabled a)"))))

(defn- form? [x h n] (and (seq? x) (= h (first x)) (= n (count x))))

(defn- recurrent
  "The premises r of (infinitely-often r), (always (eventually r)) or (and of them), or nil."
  [x]
  (cond (form? x 'infinitely-often 2) [(second x)]
        (and (form? x 'always 2) (form? (second x) 'eventually 2)) [(second (second x))]
        (and (seq? x) (= 'and (first x)) (next x)) (let [rs (map recurrent (rest x))]
                                                     (when (every? some? rs) (vec (apply concat rs))))))

(defn- parse-nested
  "Formula f when it nests a temporal operator, or nil: (always (=> p (always q))), stable
  :p :q; (eventually (always q)), :eventually-always; (leads-to R q) with R
  infinitely-often premises, :recurrent-leads-to :rs."
  [f]
  (let [[h a b] (when (seq? f) f)]
    (cond
      (and (form? f 'always 2) (form? a '=> 3) (form? (nth a 2) 'always 2))
      {:kind :stable :p (parse-pred f (second a)) :q (parse-pred f (second (nth a 2)))}
      (and (form? f 'eventually 2) (form? a 'always 2))
      {:kind :eventually-always :q (parse-pred f (second a))}
      (and (= 'leads-to h) (form? f 'leads-to 3) (recurrent a))
      {:kind :recurrent-leads-to :rs (mapv #(parse-pred f %) (recurrent a)) :q (parse-pred f b)})))

(defn parse-formula
  "Formula f as {:kind :eventually|:leads-to|:infinitely-often|:always :p :q}, or one that
  nests an operator (parse-nested)."
  [f]
  (let [h (when (seq? f) (first f))
        n (when (seq? f) (count f))]
    (cond
      (action-live/parse f) (action-live/parse f)
      (action/parse f parse-pred) (action/parse f parse-pred)
      (parse-nested f) (parse-nested f)
      (and (= 'eventually h) (= 2 n)) {:kind :eventually :q (parse-pred f (second f))}
      (and (= 'leads-to h) (= 3 n)) {:kind :leads-to :p (parse-pred f (second f)) :q (parse-pred f (nth f 2))}
      (and (= 'infinitely-often h) (= 2 n)) {:kind :infinitely-often :q (parse-pred f (second f))}
      (and (= 'always h) (= 2 n) (seq? (second f)) (= 'eventually (first (second f))) (= 2 (count (second f))))
      {:kind :infinitely-often :q (parse-pred f (second (second f)))}
      (and (= 'always h) (= 2 n)) {:kind :always :q (parse-pred f (second f))}
      :else (throw (ex-info (str "`" (pr-str f) "` is no property: (eventually p), (leads-to p q), "
                                 "(infinitely-often p), (always (eventually p)), (always p), (always (=> p (always q))), "
                                 "(eventually (always p)), (leads-to (infinitely-often r) q), (always-action A :keep v) "
                                 "or (infinitely-often (must-change A v))")
                            {::bad f})))))

(def option-keys #{:fair :rank :within :via :invariant :enable-rank :enable-via})

(defn- check-options!
  "Throws when temporal nm's options o are malformed."
  [nm o]
  (when-let [bad (seq (remove option-keys (keys o)))]
    (throw (ex-info (str "`temporal " nm "` has unknown options " (pr-str bad) "; it takes " (pr-str (sort option-keys))) {::bad bad})))
  (when (and (contains? o :fair) (not (and (vector? (:fair o)) (every? #(and (vector? %) (= 2 (count %))) (:fair o)))))
    (throw (ex-info (str "`temporal " nm "` takes :fair as a vector of [kind action], [[:weak tick]], had " (pr-str (:fair o))) {::bad (:fair o)}))))

(def ranked
  "The kinds of property a rank proves: a leads-to, eventually or infinitely-often (the
  last two also under a ◇□[A]_v premise), and □◇⟨A⟩_v."
  #{:eventually :leads-to :infinitely-often :action-eventually :action-infinitely-often :action-recurrent})

(defn- check-rank-options!
  "Throws when temporal nm's rank options o do not fit its parsed formula p."
  [nm formula p o]
  (when (and (some o [:rank :within :via :enable-rank :enable-via]) (not (contains? ranked (:kind p))))
    (throw (ex-info (str "`temporal " nm "` is no leads-to, eventually or infinitely-often, which a rank proves") {::bad formula})))
  (when (and (some o [:enable-rank :enable-via]) (not (contains? #{:eventually :leads-to :infinitely-often} (:kind p))))
    (throw (ex-info (str "`temporal " nm "` gives :enable-rank, SF1's second rank, to a property about steps; it is for a leads-to, eventually or infinitely-often") {::bad formula})))
  (when (and (contains? o :enable-via) (not (contains? o :enable-rank)))
    (throw (ex-info (str "`temporal " nm "` names :enable-via with no :enable-rank to go with it") {::bad (:enable-via o)})))
  (when (and (contains? o :within) (= :action-recurrent (:kind p)))
    (throw (ex-info (str "`temporal " nm "` gives :within, a region of states, to □◇⟨A⟩_v, whose rank ranges over every state") {::bad (:within o)})))
  ;; :within and :invariant without :rank are the region of a rank a check with
  ;; {:synthesize true} finds (writ.spec.rank-search); without it they go unused
  (when (and (contains? o :invariant) (not (or (simple-symbol? (:invariant o)) (and (vector? (:invariant o)) (every? simple-symbol? (:invariant o))))))
    (throw (ex-info (str "`temporal " nm "` takes :invariant as an invariant's name or a vector of them, had " (pr-str (:invariant o))) {::bad (:invariant o)}))))

(defn parse-temporal
  "The registration of (temporal name formula & opts): {:name :formula :form :fair [..]
  :rank :within :via :invariants [name ..] :enable-rank :enable-via}.  :invariant names the
  spec's invariants a rank's proof may assume of every state (writ-c7d.23), each one
  established by its own proof.  :enable-rank is SF1's second rank (writ-c7d.25): under a
  strongly fair :via, a rank that :enable-via's fair steps lower until :via is enabled."
  [nm formula opts]
  (when-not (simple-symbol? nm)
    (throw (ex-info (str "`temporal` is named by a symbol, had " (pr-str nm)) {::bad nm})))
  (when (odd? (count opts))
    (throw (ex-info (str "`temporal " nm "` takes its formula, then options " (pr-str (sort option-keys))) {::bad opts})))
  (let [o (apply hash-map opts)
        _ (check-options! nm o)
        p (parse-formula formula)]
    (check-rank-options! nm formula p o)
    (cond-> {:name nm :form formula :formula p
             :fair (mapv (fn [[k a]] (parse-fair k a)) (:fair o))}
      (contains? o :rank) (assoc :rank (:rank o))
      (contains? o :within) (assoc :within (parse-pred formula (:within o)))
      (contains? o :via) (assoc :via (parse-action (:via o)))
      (contains? o :enable-rank) (assoc :enable-rank (:enable-rank o))
      (contains? o :enable-via) (assoc :enable-via (parse-action (:enable-via o)))
      (contains? o :invariant) (assoc :invariants (let [i (:invariant o)] (if (symbol? i) [i] i))))))

(defn event-fairness
  "The fairness an `on`'s event declares with :fair, one per `on` form's event: {:kind
  :action :form :on true}; from the `on`'s steps, or the event anywhere for :any."
  [ons]
  (vec (for [{:keys [from events]} ons
             [ev spec] events
             :when (:fair spec)
             :let [steps (cond (= :any from) nil (vector? from) from :else [from])
                   a (if steps
                       (if (= 1 (count steps)) [(first steps) ev] (cons 'or (map #(vector % ev) steps)))
                       ev)]]
         (assoc (parse-fair (:fair spec) a) :on true))))
