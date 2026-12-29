(ns writ.spec.liveness-rank
  "A behaviour spec's `temporal` properties as a check takes them: the search's law
  (writ.spec.liveness), and for a property with a ranking (:rank), its proof by Quint's
  rules (lean/Quint/Liveness.lean, Apache-2.0, Copyright 2022 Informal Systems, by way of
  writ.lean.temporal): a law per obligation over the code, and the kernel's check that the
  obligations make the property hold of every fair behaviour.

  The obligations, over the same transitions an invariant's induction reads
  (writ.spec.behaviour-induction/transitions: each edge of a step's code, each event of
  an `on`), each ranging over the type of the position it starts from (an ann, :in, or
  for an outcome in :out its type in :out).  R is the region the rank stays in, :within or
  the property's P (P for leads-to, ¬q for eventually, everything for infinitely-often),
  m the rank, a natural number, A the fair action that makes progress (:via, or the one
  fairness the property assumes):

    g#temporal:n:within:pos      P implies R or Q                          (leads_to_mono)
    g#temporal:n:rank:tr         from R ∧ ¬Q, the transition reaches Q,
                                 or R with a rank no greater                (wf1_inv's first)
    g#temporal:n:fair:tr         from R ∧ ¬Q, a transition of A that
                                 changes the state reaches Q, or R with a
                                 smaller rank                               (its second)
    g#temporal:n:enabled:pos     from R ∧ ¬Q, a transition of A is enabled
                                 and changes the state                      (its third)

  A stutter keeps the state, so it needs none.  The property is :proved only when every
  obligation is, the routing laws the transitions rest on are (the same basis an
  invariant's induction has), and the kernel has checked the composition
  (writ.lean.temporal/spec-system!, Quint's prove_temporal_by and holds_temporal%).  What
  writ cannot state leaves it :unproved, with the reason: a position with no type, an
  event drawn from an infinite set, (enabled a) in P, Q or R,
  several fairness and no :via, a nested spec whose :out shape is no finite type or that
  the fair action takes, a nested spec whose code may touch the vars.

  An `all`'s branches run interleaved: in place of its branches' steps, its fork and its
  join, the fork's positions and transitions (writ.spec.liveness-par), each position where
  every branch is, its rank the sum of theirs.  An `any` is one transition per step it may
  start.  A nested spec is a transition to every value of the shape its interface gives
  each outcome (finite), resting on its check (:relies); its run is not said to end, so no
  rank takes it as the fair action.

  In a spec with vars a state is the position, the value and the vars, as an invariant's
  induction has it: each obligation ranges over the vars' shapes too and sets them before
  the transition runs (an event's guard and effect read and update them), reads them
  after it, and T says they are of their shapes; P, Q, R and the rank may read them,
  (fn [s v] ..), and a stutter keeps them as well (writ.lean.temporal's state carries
  them).  Inside a fork the vars are one state every branch shares: a branch's step sets
  them as it runs, and J holds of each branch at its step with the vars as they are, which
  another branch's step may have changed (writ-c7d.14)."
  (:require [clojure.string :as str]
            [writ.evidence :as evidence]
            [writ.spec.action-live-model :as action-live-model]
            [writ.spec.action-model :as action-model]
            [writ.spec.action-proof :as action-proof]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-env :as benv]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-induction :as induction]
            [writ.spec.behaviour-route :refer [entry-type]]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.interface :as iface]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-par :as par]
            [writ.spec.model-search :as ms]))

;; --- the proof's parts ---------------------------------------------------------------------

(defn enabled-in? [p]
  (boolean (or (:enabled p) (some enabled-in? (concat (:or p) (:and p) (keep p [:not :of]))))))

(defn pred-form
  "The test that state predicate p holds at position pos (a step or an outcome) of value x
  and, in a spec with vars, the vars' map vm (a predicate (fn [s v] ..) reads it)."
  ([p pos x] (pred-form p pos x nil))
  ([p pos x vm]
   (cond
     (:or p) (cons 'or (map #(pred-form % pos x vm) (:or p)))
     (:and p) (cons 'and (map #(pred-form % pos x vm) (:and p)))
     (:not p) (list 'not (pred-form (:not p) pos x vm))
     (:of p) (let [at (pred-form (:of p) pos x vm)]
               (if (false? at) false (list 'and at (bh/apply-pred (:pred p) [x vm] 1))))
     (:pred p) (list 'boolean (bh/apply-pred (:pred p) [x vm] 1))
     (:step p) (= (:step p) pos)
     (:out p) (= (:out p) pos))))

(defn helpful
  "The fair action that makes the rank's progress, {:kind :action}, or {:why ..}."
  [e p]
  (let [fs (lv/fairness e p)]
    (cond
      (:via p) (or (first (filter #(= (:via p) (:action %)) fs))
                   {:why (str ":via " (pr-str (:via p)) " is none of the fairness the property assumes")})
      (= 1 (count fs)) (first fs)
      (empty? fs) {:why "the property assumes no fairness, so a behaviour may stutter forever: no rank proves it"}
      :else {:why (str "the property assumes " (count fs) " fairness; name the one whose steps lower the rank with :via")})))

(defn entry-positions
  "The positions of ps no transition of ts enters but some leaves: a first wait step, as
  init {:begin system} is (writ-c7d.58)."
  [ps ts]
  (let [entered (set (map :to ts))
        left (set (map :from ts))]
    (set (filter #(and (left %) (not (entered %))) ps))))

(declare label-of)

(defn- taken [A ts] (set (keep-indexed (fn [i tr] (when (and (:action A) (lv/takes? (:action A) (label-of tr))) i)) ts)))

(defn entry-route
  "How p's rank starts past the entry positions, when the fair action A leaves some entry
  position by no transition: {:entry #{pos}} for a leads-to (P must imply Q there), and
  for ◇ and □◇ with :fair0 (the indices of the transitions of F0) and :F0, a fairness p
  assumes whose action leaves every entry position, under which the run gets past them;
  nil when A leaves each, or {:why} when no fairness does."
  [e p A ps ts]
  (let [entry (entry-positions ps ts)
        leaves? (fn [f pos] (some #(= pos (:from (nth ts %))) (taken f ts)))]
    (when (and (:action A) (seq entry) (some #(not (leaves? A %)) entry))
      (if (= :leads-to (get-in p [:formula :kind]))
        {:entry entry}
        (if-let [F0 (first (filter (fn [f] (every? #(leaves? f %) entry)) (lv/fairness e p)))]
          {:entry entry :F0 F0 :fair0 (taken F0 ts)}
          {:why (str "the fair action is not enabled at " (str/join ", " (map #(str "`" % "`") (sort-by str entry)))
                     ", which no transition enters, and no fairness the property assumes leaves "
                     (if (= 1 (count entry)) "it" "each of them"))})))))

(defn lead-route
  "SF1's lead action W for p's :enable-rank, given the helpful A (strong) and the fairness
  F0 the entry route leaves by: :enable-via's, else the one other fairness that takes a
  transition from a position past the entry: {:W :fair} or {:why}."
  [e p A F0 ts inner?]
  (when (contains? p :enable-rank)
    (let [fs (lv/fairness e p)
          useful? (fn [f] (some #(inner? (:from (nth ts %))) (taken f ts)))]
      (cond
        (not= :strong (:kind A))
        {:why ":enable-rank is SF1's, for a strongly fair :via; under weak fairness the action must be enabled throughout"}
        (:enable-via p)
        (if-let [W (first (filter #(= (:enable-via p) (:action %)) fs))]
          {:W W :fair (taken W ts)}
          {:why (str ":enable-via " (pr-str (:enable-via p)) " is none of the fairness the property assumes")})
        :else
        (let [cands (filter #(and (not= (:action %) (:action A)) (not= (:action %) (:action F0)) (useful? %)) fs)]
          (if (= 1 (count cands))
            {:W (first cands) :fair (taken (first cands) ts)}
            {:why (str "name the fair action whose steps lower :enable-rank with :enable-via ("
                       (count cands) " could)")}))))))

(defn- outs-of [e] (vec (sort-by str (distinct (for [[_ edges] (:behaviour-graph e), [_ t] edges :when (keyword? t)] t)))))

(defn positions
  "The positions of e's states: every step but a join's, the first first, then the outcomes in :out."
  [e]
  (into (induction/positions e) (outs-of e)))

(defn- carrier
  "The type the values at position pos range over, or nil: at a fork's, the Tuple of its
  branches' (writ.spec.liveness-par)."
  [{:keys [e] :as ctx} pos]
  (cond (keyword? pos) (get (:out e) pos)
        (par/par? pos) (par/carrier e #(carrier ctx %) pos)
        :else (induction/carrier-of ctx pos)))

(defn pos-name
  "Position pos as a law's name shows it."
  [pos]
  (if (par/par? pos) (:id pos) (str pos)))

(defn label-of [{:keys [from o kind step]}]
  (case kind
    :env [:event from o]
    :par-env [:event step o]
    :par-move [:step step]
    [:step from]))

(defn env-some
  "Some value of event transition tr's parameters takes it to a state arrival holds of.
  state, for a spec with vars, sets them around each try, as benv/transition-form's does."
  ([tr arrival] (env-some tr arrival nil))
  ([tr arrival state] (env-some tr 'in arrival state))
  ([tr x arrival state]
  (let [mp (into {} (for [[k] (:with tr)] [k (symbol (str "p__" (name k)))]))
        inline? (some? state)
        after (if (:by tr) (benv/applied (:by tr) x mp inline?) x)
        body (list 'let ['in__1 after] (arrival 'in__1))
        body (if (:when tr) (list 'and (benv/applied (:when tr) x mp inline?) body) body)
        body (if state (state body) body)
        draw (fn [inner [k s]]
               (let [drawn (into {} (for [[k'] (take-while #(not= k (first %)) (:with tr))] [k' (get mp k')]))]
                 (list 'boolean (list 'some (list 'fn [(get mp k)] inner) (benv/items-form s x drawn)))))]
    (reduce draw body (reverse (:with tr))))))

(defn vars-map
  "The form of e's vars as a rank's law binds them, {:total v__total ..}, or nil without."
  [e]
  (when (seq (bvars/declared e))
    (into {} (for [[sym] (bvars/declared e)] [(keyword (str sym)) (symbol (str "v__" sym))]))))

(defn run-form
  "Transition tr from `in` reaches a state arrival holds of: every way it goes (:all), or
  some way (:some).  arrival is a fn of the value's form and the form of the vars' map
  after the step: in a spec with vars, they are set to the law's binders before the
  transition runs (for an event, before each value of its parameters is tried) and read
  after it, vars__post; nil without vars.  A fork's branch step sets and reads them as a
  step does; a nested spec's transition keeps them (unstated refuses one whose code may
  touch them, writ.spec.behaviour-vars/nested-frame)."
  [{:keys [e] :as ctx} tr arrival mode]
  (cond
    ;; a fork's: one branch's step from where every branch is, the vars set around it and
    ;; read after it, as a step's own
    ;; an event at a branch's step: the vars set around each value of its parameters
    (= :par-env (:kind tr))
    (if (seq (bvars/declared e))
      (let [state #(list 'writ.spec.vars/with-vars (vec (interleave (bvars/qualified e) (take-nth 2 (bvars/binders e)))) %)]
        (par/run-form ctx tr (fn [x'] (list 'let ['vars__post (bvars/vars-now e)] (arrival x' 'vars__post))) mode
                      {:state state :some (fn [env x arr] (env-some env x arr state))}))
      (par/run-form ctx tr #(arrival % nil) mode {:some (fn [env x arr] (env-some env x arr nil))}))
    (contains? #{:par-enter :par-move} (:kind tr))
    (if (seq (bvars/declared e))
      (list 'writ.spec.vars/with-vars (vec (interleave (bvars/qualified e) (take-nth 2 (bvars/binders e))))
            (par/run-form ctx tr (fn [x'] (list 'let ['vars__post (bvars/vars-now e)] (arrival x' 'vars__post))) mode))
      (par/run-form ctx tr #(arrival % nil) mode))
    ;; a nested spec moves as its interface allows: every value of the shape its :out
    ;; gives the outcome, a finite type (unstated says so where it is not)
    (= :nested (:kind tr))
    (list (if (= :all mode) 'every? 'some)
          (list 'fn ['out__nested]
                ;; the vars as they were (unstated where its code may touch them)
                (list 'let ['in__1 (bgraph/passing e (:from tr) (:o tr) 'out__nested)]
                      (arrival 'in__1 (vars-map e))))
          (list 'quote (vec (ms/nested-values (:from tr) (:o tr)))))
    (not (seq (bvars/declared e)))
    (let [arr #(arrival % nil)]
      (cond
        (not= :env (:kind tr)) (bh/run-hops [(bh/outcome-hop ctx (:from tr) (:o tr))] 'in arr mode 1)
        (= :all mode) (benv/transition-form tr 'in arr)
        :else (env-some tr arr)))
    :else
    (let [state #(list 'writ.spec.vars/with-vars (vec (interleave (bvars/qualified e) (take-nth 2 (bvars/binders e)))) %)
          arr (fn [x'] (list 'let ['vars__post (bvars/vars-now e)] (arrival x' 'vars__post)))]
      (cond
        (not= :env (:kind tr)) (state (bh/run-hops [(bh/outcome-hop ctx (:from tr) (:o tr))] 'in arr mode 1))
        (= :all mode) (benv/transition-form tr 'in arr {:state state})
        :else (env-some tr arr state)))))

(defn conj-form [ts]
  (let [ts (remove true? ts)]
    (cond (some false? ts) false
          :else (case (count ts) 0 true 1 (first ts) (cons 'and ts)))))

(defn implies-form
  "h => body, true when h is false (a hypothesis at a position it cannot hold at)."
  [h body]
  (if (false? h) true (list '=> h body)))

(defn region
  "The region the proof assumes, as forms of a position, a value and, in a spec with vars,
  the vars' map: T, that the value has the position's type (its carrier) and the vars
  their shapes, and J, that they meet the invariants :invariant names there."
  [{:keys [e spec-ns] :as ctx} p]
  (let [invs (keep (fn [n] (some #(when (= n (:name %)) %) (induction/invariants e))) (:invariants p))]
    {:T (fn [pos x & [vm]]
          (let [t (carrier ctx pos)]
            (conj-form (concat (when-not (iface/any?* t) [(iface/shape-test spec-ns t x)])
                               (when vm (for [[sym t] (bvars/declared e)]
                                          (iface/shape-test spec-ns t (list (keyword (str sym)) vm))))))))
     :J (fn [pos x & [vm]] (conj-form (for [inv invs, pr (induction/preds-at inv pos)] (bh/apply-pred pr [x vm] 1))))}))

(defn shape
  "Property p's parts as forms of a position and a value: P, Q, R, the rank m and that it
  is a natural number, and the region T and J."
  [ctx p]
  (let [f (:formula p)
        Q (fn [pos x & [vm]] (pred-form (:q f) pos x vm))
        P (case (:kind f)
            :leads-to (fn [pos x & [vm]] (pred-form (:p f) pos x vm))
            :eventually (fn [pos x & [vm]] (list 'not (Q pos x vm)))
            :infinitely-often (constantly true))
        rank-of (fn [rank] (fn [pos x & [vm]] (if (map? rank)
                                                (if-let [r (get rank pos)] (bh/apply-pred r [x vm] 1) 0)
                                                (bh/apply-pred rank [x vm] 1))))
        nat-of (fn [m] (fn [pos x & [vm]] (let [r (m pos x vm)]
                                            (if (number? r)
                                              (nat-int? r)
                                              (list 'let ['r__rank r] '(and (integer? r__rank) (<= 0 r__rank)))))))
        m (rank-of (:rank p))
        l (when (contains? p :enable-rank) (rank-of (:enable-rank p)))]
    (merge
     (region ctx p)
     (cond->
       {:P P :Q Q :R (if (:within p) (fn [pos x & [vm]] (pred-form (:within p) pos x vm)) P) :m m
        ;; a natural number, as the prover reads one (nat-int? is outside it); a literal is checked here
        :nat (nat-of m)}
       ;; SF1's second rank, and that it is a natural number
       l (assoc :l l :lnat (nat-of l))))))

(defn with-values? [a] (boolean (or (:with a) (some with-values? (:or a)))))

(defn- transition-reasons
  "Why transitions ts cannot be followed by a rank whose helpful action is A: one marked
  unstated, a nested spec's whose shape is no finite type, that A takes, or whose code
  may touch the vars, an event's."
  [e A ts]
  (concat
    (keep :unstated ts)
    ;; a nested spec keeps the vars where no code it runs touches them
    (when (seq (bvars/declared e))
      (distinct (keep #(when (= :nested (:kind %)) (bvars/nested-frame e (:from %))) ts)))
    (for [tr ts :when (= :nested (:kind tr))
          why [(when (nil? (ms/nested-values (:from tr) (:o tr)))
                 (str "`" (:from tr) "` is a nested spec whose :out gives " (:o tr) " a shape that is no finite type"))
               (when (and (:action A) (lv/takes? (:action A) (label-of tr)))
                 (str "the fair action takes `" (:from tr) "`, a nested spec, whose runs its interface does not "
                      "say end: no rank can rest on it"))]
          :when why]
      why)
    (keep #(case (:kind %)
             :env (benv/transition-unstated e %)
             :par-env (benv/transition-unstated e (:env %))
             nil)
          ts)))

(defn- untyped
  "Why position pos has no type its values range over."
  [pos]
  (cond (keyword? pos) (str "the outcome " pos " has no type in :out to range over")
        (par/par? pos) (str "a step of " (:id pos) " has no type its values range over"
                            " (give it an ann of one parameter)")
        :else (str "step `" pos "` has no type its values range over (give it an ann of one parameter)")))

(defn unstated
  "Why ctx's spec's ranking proof of p cannot be stated, given the helpful action A."
  [{:keys [e] :as ctx} p A ps ts]
  (let [f (:formula p)]
    (vec (distinct
           (concat
             (when (:why A) [(:why A)])
             (when (with-values? (:action A))
               ["the fair action names an event's parameter values, which the transitions a rank follows do not carry"])
             (for [x [(:p f) (:q f) (:within p)] :when (and x (enabled-in? x))]
               "(enabled a) in a ranked property's predicates is not stated over the code")
             (transition-reasons e A ts)
             (map untyped (filter #(nil? (carrier ctx %)) ps)))))))

(defn obligation
  "The law of p's obligation id, over the values at position pos."
  [{:keys [e gname] :as ctx} p id pos body spec-only?]
  (cond-> {:name (symbol (str gname "#temporal:" (:name p) ":" id))
           :kind (if spec-only? :spec-fact :temporal)
           :oid (str "behaviour." gname ".temporal." (:name p) "." (str/replace id ":" "."))
           ;; with vars, over every value of their shapes too
           :prop (bgraph/with-mapped-calls e (list 'forall (into ['in (carrier ctx pos)] (bvars/binders e)) body))
           :explain (str "an obligation of `" (:name p) "`'s ranking, " id)
           ;; a transition that cannot fire from the region is one it need not follow:
           ;; a hypothesis no input meets proves the obligation, as Quint's wf1_inv takes it
           :vacuous-ok true}
    ;; of the spec's predicates alone, no code: a fact the proof needs, as a
    ;; guard's own laws are, so it need not call the target
    spec-only? (assoc :guard-law true :step-of gname :spec-fact true)))

(defn keep-obligations
  "Each transition from a state of the region reaches a value of the type of the position
  it goes to (T), so every state of a behaviour from the first is in T."
  [{:keys [e] :as ctx} p {:keys [T J]} ts]
  (for [tr ts
        :let [{:keys [from to]} tr
              vm (vars-map e)
              arrive (fn [x' post] (T to x' post))]]
    (if (true? (arrive 'x (when vm 'vars__post)))
      (obligation ctx p (str "keep:" (:id tr)) from true true)
      (obligation ctx p (str "keep:" (:id tr)) from
                  (let [run (run-form ctx tr arrive :all)] (if (true? (J from 'in vm)) run (list '=> (J from 'in vm) run)))
                  ;; an event with no code keeps the value, and a nested spec's interface
                  ;; gives it: a fact of the types alone
                  (or (and (= :env (:kind tr)) (nil? (:by tr))) (= :nested (:kind tr)))))))

(defn in-region
  "The test that the state at position pos of value x (and vars' map vm) is in the
  region, T and J."
  [{:keys [T J]} pos x & [vm]]
  (conj-form [(T pos x vm) (J pos x vm)]))

(defn step-obligations
  "From R ∧ ¬Q in the region, each transition reaches Q or R with a rank no greater, or
  leaves the region (which the keep obligations and the invariants rule out); a fair one
  that changes the state, a smaller one."
  [{:keys [e] :as ctx} p {:keys [Q R m nat J] :as sh} ts fair & [inner?]]
  (for [[i tr] (map-indexed vector ts)
        :when ((or inner? any?) (:from tr))
        fair? (if (contains? fair i) [false true] [false])
        :let [{:keys [from to]} tr
              vm (vars-map e)
              ;; each rank compared is a natural number, checked where it is
              ok (:ok sh)
              arrival (fn [x' post]
                        (list* 'or
                               (list 'not (in-region sh to x' post))
                               ;; under a ◇□[A]_v premise, only a step that meets it counts
                               (concat (when ok [(list 'not (ok from to x'))])
                                       ;; a stutter: the same position, value and vars
                                       [(if fair? (conj-form [(= to from) (list '= x' 'in) (if vm (list '= post vm) true)]) false)
                                        (Q to x' post)
                                        (list 'and (R to x' post) (nat to x' post) (nat from 'in vm)
                                              (list (if fair? '< '<=) (m to x' post) (m from 'in vm)))])))]]
    (let [h (conj-form [(J from 'in vm) (R from 'in vm) (list 'not (Q from 'in vm))])]
      (obligation ctx p (str (if fair? "fair:" "rank:") (:id tr)) from
                  (implies-form h (run-form ctx tr arrival :all))
                  ;; a nested spec's transition runs no code of the target: its interface's
                  (or (false? h) (= :nested (:kind tr)))))))

(defn- moves-form
  "Some transition among the indices fair from position pos is enabled and changes the
  state, or false when none leaves pos."
  [{:keys [e] :as ctx} pos ts fair]
  (let [vm (vars-map e)
        moves (for [[i tr] (map-indexed vector ts)
                    :when (and (contains? fair i) (= pos (:from tr)))]
                (run-form ctx tr (fn [x' post] (list 'not (list* 'and (= (:to tr) pos) (list '= x' 'in)
                                                               (when vm [(list '= post vm)]))))
                          :some))]
    (if (seq moves) (cons 'or moves) false)))

(defn enabled-obligations
  "From R ∧ ¬Q, a fair transition is enabled that changes the state; with SF1's lead rank
  l (:l), where l is 0, and l is a natural number there."
  [{:keys [e] :as ctx} p {:keys [Q R J l lnat]} ps ts fair & [inner?]]
  (for [pos ps
        :when ((or inner? any?) pos)
        :let [vm (vars-map e)
              moves (moves-form ctx pos ts fair)
              h (conj-form [(J pos 'in vm) (R pos 'in vm) (list 'not (Q pos 'in vm))])
              body (if l
                     (conj-form [(lnat pos 'in vm) (list 'or (list 'not= 0 (l pos 'in vm)) moves)])
                     moves)]]
    (obligation ctx p (str "enabled:" (pos-name pos)) pos
                (implies-form h body)
                (or (and (false? moves) (not l)) (false? h)))))

(defn lead-obligations
  "SF1's third premise by the second rank l over W's transitions (wfair): from R ∧ ¬Q with
  l above 0, a transition into R ∧ ¬Q raises l not, one of W that changes the state lowers
  it, and W is enabled (Writ.Liveness.enabled_by_rank)."
  [{:keys [e] :as ctx} p {:keys [Q R J l lnat] :as sh} ps ts wfair inner?]
  (concat
    (for [[i tr] (map-indexed vector ts)
          :when (inner? (:from tr))
          fair? (if (contains? wfair i) [false true] [false])
          :let [{:keys [from to]} tr
                vm (vars-map e)
                arrival (fn [x' post]
                          (list 'or
                                (list 'not (in-region sh to x' post))
                                (list 'not (R to x' post))
                                (Q to x' post)
                                (if fair? (conj-form [(= to from) (list '= x' 'in) (if vm (list '= post vm) true)]) false)
                                (list 'and (lnat to x' post) (lnat from 'in vm)
                                      (list (if fair? '< '<=) (l to x' post) (l from 'in vm)))))
                h (conj-form [(J from 'in vm) (R from 'in vm) (list 'not (Q from 'in vm)) (list 'not= 0 (l from 'in vm))])]]
      (obligation ctx p (str (if fair? "lead-fair:" "lead-step:") (:id tr)) from
                  (implies-form h (run-form ctx tr arrival :all))
                  (false? h)))
    (for [pos ps
          :when (inner? pos)
          :let [vm (vars-map e)
                moves (moves-form ctx pos ts wfair)
                h (conj-form [(J pos 'in vm) (R pos 'in vm) (list 'not (Q pos 'in vm))])]]
      (obligation ctx p (str "lead-enabled:" (pos-name pos)) pos
                  (implies-form h (conj-form [(lnat pos 'in vm) (list 'or (list '= 0 (l pos 'in vm)) moves)]))
                  (false? h)))))

(defn entry-obligations
  "At each entry position: for a leads-to, P implies Q (no rank runs there); for ◇ and □◇,
  the action F0 that leaves them is enabled (fair0 its transitions)."
  [{:keys [e] :as ctx} p {:keys [P Q J]} ts {:keys [entry fair0]}]
  (for [pos (sort-by str entry)
        :let [vm (vars-map e)]]
    (if (= :leads-to (get-in p [:formula :kind]))
      (obligation ctx p (str "entry:" (pos-name pos)) pos
                  (implies-form (conj-form [(J pos 'in vm) (P pos 'in vm)]) (Q pos 'in vm)) true)
      (let [moves (moves-form ctx pos ts fair0)
            h (J pos 'in vm)]
        (obligation ctx p (str "entry-enabled:" (pos-name pos)) pos
                    (if (true? h) moves (implies-form h moves))
                    ;; an event with no code that leaves the position: a fact of the graph
                    (or (false? moves)
                        (every? #(and (= :env (:kind %)) (nil? (:by %)))
                                (for [i fair0 :let [tr (nth ts i)] :when (= pos (:from tr))] tr))))))))

(declare plan-with)

(defn relying-on-nested
  "laws, each over a nested spec's transition of ts (by its id) resting on that spec's
  interface, :relies its step, so a check runs that spec's check too."
  [ts laws]
  (let [nested (into {} (for [tr ts :when (= :nested (:kind tr))] [(:id tr) (:from tr)]))]
    (for [l laws
          :let [id (second (re-find #":(?:keep|rank|fair):(.+)$" (str (:name l))))]]
      (if-let [s (get nested id)] (update l :relies (fnil conj #{}) s) l))))

(defn plan
  "The ranking proof of property p of ctx's spec: {:ps :ts :fair #{i} :strong? :kind
  :within? :code? :laws [law] :unstated [why]}, or nil for a property with no :rank.  A
  property about steps, □◇⟨A⟩_v or a ◇□[A]_v premise, is writ.spec.action-live-rank's,
  whose plan names the kernel's check of it (:system!)."
  [ctx p]
  (when (contains? p :rank)
    (if (contains? #{:eventually :leads-to :infinitely-often} (get-in p [:formula :kind]))
      (plan-with ctx p (shape ctx p))
      ((requiring-resolve 'writ.spec.action-live-rank/plan) ctx p))))

(defn transition-system
  "The positions and transitions a rank follows over ctx's spec: {:ps :ts :fs}, as an
  action property's induction has them (writ.spec.action-proof/system): the steps an
  `all` starts interleaved, fs its forks."
  [ctx]
  (action-proof/system ctx))

(defn lifted
  "Property parts sh over the fork positions of fs as well (writ.spec.liveness-par/lift)."
  [ctx fs sh]
  (par/lift ctx fs #(carrier ctx %) sh))

(defn plan-with
  "plan, with the property's parts as forms given (shape, and :ok, the test that a step
  meets [A]_v, when only such steps count)."
  [{:keys [e] :as ctx} p sh]
  (let [{:keys [fs ps ts]} (transition-system ctx)
        sh (lifted ctx fs sh)
        A (assoc (helpful e p) :ok (:ok sh))
        fair (taken A ts)
        ;; a first wait step the fair action does not leave: the rank runs past it (writ-c7d.58)
        ;; (not under a ◇□[A]_v premise, whose kernel system has no entry route)
        route (when (and (nil? (:ok sh)) (contains? #{:eventually :leads-to :infinitely-often} (get-in p [:formula :kind])))
                (entry-route e p A ps ts))
        entry (set (:entry route))
        inner? #(not (contains? entry %))
        ;; SF1 for a strongly fair A with :enable-rank (writ-c7d.25)
        lead (lead-route e p A (:F0 route) ts inner?)
        {:keys [P Q R J]} sh
        why (vec (distinct (concat (unstated ctx p A ps ts) (keep :why [route lead]))))
        laws (when (empty? why)
               (concat
                 (when (:within p)
                   (let [vm (vars-map e)]
                     (for [pos ps :when (inner? pos)]
                       (obligation ctx p (str "within:" (pos-name pos)) pos
                                   (implies-form (conj-form [(J pos 'in vm) (P pos 'in vm)]) (list 'or (R pos 'in vm) (Q pos 'in vm))) true))))
                 (when (seq entry) (entry-obligations ctx p sh ts route))
                 (keep-obligations ctx p sh ts)
                 (step-obligations ctx p sh ts fair inner?)
                 (when lead (lead-obligations ctx p sh ps ts (:fair lead) inner?))
                 (enabled-obligations ctx p sh ps ts fair inner?)))
        laws (relying-on-nested ts laws)]
    {:ps ps :ts (mapv #(select-keys % [:from :to]) ts) :fair fair :strong? (= :strong (:kind A))
     ;; the kernel's options for the entry route and SF1 (writ.lean.temporal/system-forms)
     :opts (cond-> {}
             (seq entry) (assoc :entry entry)
             (:F0 route) (assoc :fair0 (:fair0 route) :strong0? (= :strong (get-in route [:F0 :kind])))
             (:W lead) (assoc :lead {:fair (:fair lead) :strong? (= :strong (get-in lead [:W :kind]))}))
     ;; does the code move any transition (else no routing law ties it to the graph's)
     :code? (boolean (some #(not= :env (:kind %)) ts))
     :kind (:kind (:formula p)) :within? (contains? p :within) :laws (vec laws) :unstated why}))

;; --- the laws a check runs --------------------------------------------------------------------

(defn spec-laws
  "The laws of e's `temporal` properties: each one's search, and its ranking's obligations."
  [spec-ns e opts]
  (if (and (:behaviour-graph e) (entry-type e) (seq (lv/properties e)))
    (let [ctx (assoc (bh/law-ctx e) :spec-ns spec-ns)
          depth (bh/depth-of e opts)]
      (vec (concat (mapv #(update % :prop (fn [p] (bgraph/with-mapped-calls e p)))
                         (lv/laws spec-ns e (:gname ctx) depth (benv/uses spec-ns e)))
                   (mapcat #(:laws (plan ctx %)) (lv/properties e))
                   (action-model/spec-laws ctx e))))
    []))

;; --- what the check makes of them ---------------------------------------------------------------

(defn- kernel-system [e p {:keys [ps ts fair kind within? strong? system! opts]} kopts]
  (induction/system-check
   kopts #(if system!
            (system! (str (:target e) "." (:name p)))
            ((requiring-resolve 'writ.lean.temporal/shape-system!)
             (str (:target e) "." (:name p))
             (merge opts {:ps ps :ts ts :fair fair :kind kind :within? within? :strong? strong?})))))

(defn- proved?
  "Is law result r proved: by writ, or by the kernel though writ only tested it?"
  [r]
  (or (= :proved (:status r)) (evidence/kernel-checked? r)))

(defn- obligation-reasons
  "Why the obligations rs of plan pl leave the property unproved, if they do."
  [pl rs]
  (let [st :status
        ;; a law whose hypothesis never held is undecided, not broken
        failed (filter #(and (= :failed (st %)) (not (:no-hypothesis %))) rs)
        undecided (remove #(or (contains? #{:proved :tested} (st %)) (some #{%} failed)) rs)
        missing (count (filter nil? rs))]
    (concat
      (:unstated pl)
      (for [r failed] (str "the ranking's obligation " (:law r) " fails"))
      (for [r undecided :when r] (str (:law r) " is not decided"))
      (when (pos? missing) [(str missing " of the ranking's obligations did not run")])
      (when (and (seq rs) (empty? failed) (empty? undecided) (not-every? proved? rs))
        [(str "the ranking's obligations are tested, not proved: "
              (str/join ", " (map :law (remove proved? rs))))]))))

(defn- verdict-of [search kernel]
  ;; a search law that threw failed on no run: no verdict
  (cond (action-proof/broken? search) :violated
        (= :kernel-checked (:status kernel)) :proved
        (contains? #{:tested :proved} (:status search)) :tested
        :else :unproved))

(defn- region-reasons
  "Why the invariants p's region assumes (:invariant) do not hold of every reachable state
  for certain: each must be proved, by induction or by a model check's certificate."
  [{:keys [invariant-verdicts]} p]
  (for [i (:invariants p)
        :let [v (get invariant-verdicts i)]
        :when (not= :proved v)]
    (str "the region's invariant `" i "` is " (if v (name v) "not checked") ", not proved")))

(defn- summary
  [{:keys [e gname] :as ctx} p by-name basis]
  (let [search (get by-name (lv/law-name gname p))
        pl (plan ctx p)
        rs (map #(get by-name (:name %)) (:laws pl))
        ;; the routing ties the code's transitions to the graph's; events need none, but
        ;; why the basis does not hold (a driver, an event with an effect) holds of them too
        basis (update (if (:code? pl) basis (assoc basis :laws [] :capped []))
                      :unproved into (region-reasons ctx p))
        obligations-proved? (and pl (empty? (:unstated pl)) (seq rs) (every? proved? rs))
        kernel (when (and obligations-proved? (empty? (:unproved basis)) (empty? (:capped basis)))
                 (kernel-system e p pl (:kernel-opts ctx)))
        verdict (verdict-of search kernel)
        reasons (vec (concat
                       (when pl (concat (obligation-reasons pl rs) (:unproved basis) (:capped basis)))
                       (when (and kernel (not= :kernel-checked (:status kernel)))
                         [(str "the kernel did not check the composition: " (induction/kernel-reason kernel))])
                       (when (= :unproved verdict)
                         [(str "the search " (if search (str "is " (name (or (:status search) :not-run))) "did not run")
                               (when-let [d (:error search)] (str ": " d)))])))]
    (cond-> {:property (:name p) :formula (:form p) :verdict verdict
             :fairness (mapv (fn [f] [(:kind f) (:form f)]) (lv/fairness e p))
             :search (lv/law-name gname p)
             :obligations (vec (for [[l r] (map vector (:laws pl) rs)]
                                 (cond-> {:law (:name l) :status (:status r)}
                                   ;; when the check took its laws to the kernel
                                   (:kernel r) (assoc :kernel (get-in r [:kernel :status])))))
             :reasons (if (= :proved verdict) [] reasons)
             :routing (when pl (select-keys basis [:laws :capped :about]))}
      kernel (assoc :kernel kernel))))

(defn synthesis-text
  "What the search for a rank (writ.spec.rank-search) found, as the report says it."
  [{:keys [rank via none states enable-rank enable-via]}]
  (if rank
    (str "a rank was found over the " states " states searched, and is proved as any :rank is;"
         " paste it as :rank " (pr-str rank) (when via (str " :via " (pr-str via)))
         (when enable-rank (str " :enable-rank " (pr-str enable-rank)))
         (when enable-via (str " :enable-via " (pr-str enable-via))))
    (str "no rank found: " none)))

(defn- verdict-text [{:keys [property formula verdict fairness obligations reasons kernel routing synthesized]}]
  (str "  temporal `" property "` " (pr-str formula)
       (if (seq fairness)
         (str ", under " (str/join ", " (map (fn [[k a]] (str (name k) " " (pr-str a))) fairness)))
         ", with no fairness")
       ": "
       (case verdict
         :proved (str "proved by its ranking, " (count obligations) " obligations proved"
                      (when (and (seq obligations) (every? #(= :kernel-checked (:kernel %)) obligations))
                        " and kernel-checked")
                      " and the composition kernel-checked (" (:theorem kernel) ")"
                      (when (:about routing) (str "\n    proved " (:about routing))))
         :tested "no fair lasso breaks it in the states searched from each input: tested, not proved"
         :violated "broken by a fair lasso (the law's run)"
         :unproved "unproved")
       (when (and (seq reasons) (not= :violated verdict))
         (str "\n    " (if (= :tested verdict) "not proved: " "") (str/join "; " reasons)))
       (when synthesized
         (str "\n    synthesis: " (synthesis-text synthesized)))))

(defn results-with
  "A summary of each of e's properties (:text among its keys), given the check's results
  and the summaries of e's invariants (their verdicts, which a region rests on); opts, the
  check's, give the kernel's checks of the compositions their budget (:kernel {:max-heartbeats n :timeout-ms n})."
  [spec-ns e results & [invariant-results opts]]
  (let [ctx (assoc (bh/law-ctx e) :spec-ns spec-ns
                   :invariant-verdicts (into {} (map (juxt :invariant :verdict) invariant-results))
                   :kernel-opts (induction/kernel-options opts)
                   ;; the certificates the kernel built with the laws, when the check asked for it
                   :kernel-certificates (:writ.spec.model-check/kernel opts))
        by-name (into {} (map (juxt :law identity) results))
        basis (induction/routing-basis ctx results)]
    (mapv #(if (= :always-action (get-in % [:formula :kind]))
             (action-model/results-of ctx % by-name basis (lv/law-name (:gname ctx) %))
             (let [s (action-live-model/with-model-check spec-ns e % (induction/with-synthesized (summary ctx % by-name basis) %))]
               (assoc s :text (verdict-text s))))
          (lv/properties e))))
