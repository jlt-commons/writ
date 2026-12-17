(ns writ.spec.liveness
  "A behaviour spec's `temporal` properties under its fairness, checked by searching every
  state its behaviours reach from an input, as TLC and Veil's model checker do: a fair
  lasso that breaks a property is a real failure, shown as the lasso; none within the
  bounds leaves it tested, never proved (a proof is a ranking's, writ.spec.liveness-rank).

  The semantics is TLA+'s, as quint's lean/Quint/Temporal.lean gives it (Apache-2.0,
  Copyright 2022 Informal Systems): a behaviour is an infinite sequence of states, a step
  entered with a value or an outcome in :out the run ended in, each the one before's
  successor by an action (a step's code, or an event of an `on`) or the same state again,
  a stutter, which every state may take forever unless fairness forbids it.  WF_v(A)
  forbids a behaviour that from some point on has ⟨A⟩_v enabled at every state and never
  takes it; SF_v(A) one that has it enabled infinitely often and takes it finitely often.
  A step of A that leaves the state as it was is no ⟨A⟩_v step (fairness.qnt's `noop`).

  The graph side (components, fair parts, lassos) is writ.spec.lasso's.  The search (`state-graph`) is writ.spec.env-run's: every state from one input, each
  event with every value of its parameters, the steps' code run as it is, at most
  `max-states`.  A property's violation is a fair cycle, found as TLC and Veil find one,
  over the strongly connected components of the states its negation keeps:

    (eventually q)        the states ¬q reached from the first through ¬q only
    (leads-to p q)        the states ¬q reached through ¬q from a p ∧ ¬q one
    (infinitely-often q)  the states ¬q reached through ¬q from any one
    (always p)            no cycle: the first state reached where p fails
    (always (=> p (always q)))  no cycle: the first state where q fails at or after p
    (eventually (always q))     every state, the loop to visit a ¬q one
    (leads-to R q)        as infinitely-often, the loop to visit each premise r of R
    (always-action A)     no cycle: the first step, breadth first, that breaks [A]_v
    ◇□[A]_v → ◇p, → □◇p   a fair lasso whose loop's steps meet [A]_v and states are ¬p
                          (writ.spec.action)
    □◇⟨A⟩_v               a fair lasso whose loop takes no ⟨A⟩_v step (writ.spec.action-live)

  Tarjan's search, from those roots in the order breadth-first search reaches them, each
  state's actions in their order and the stutter last, completes the components; the
  first fair one is the lasso's loop (Emerson and Lei's refinement for strong fairness: a
  component where an SF action is enabled and never taken is searched again without the
  states it is enabled at).  The lasso is the shortest stem to it and a loop that visits
  every state of it and takes a step of each fairness its taking satisfies; a component
  of one state with no such step loops by stuttering.  This picks the same lassos as
  Veil's checker on quint's kettle.qnt and tlcLeadsTo.qnt (quint/testFixture/veil).

  The counterexample is a writ.trace with :loop (quint's veilItf lasso: the stem ends at
  the state the loop starts from, the states after it the rest of the loop, and the last
  state steps back to it), :meta :kind :lasso :reachable true.

  A spec with vars keeps them in its states, [step value vars] (writ.spec.action), set
  before a step's code or an event's guard and effect runs and read after it, as the
  model checker's search does (writ.spec.model-search); a state predicate (fn [s v] ..)
  reads the value and the vars, by name, as an invariant's does.  Where the spec asks for a model check whose search saw
  every reachable state, the search from an input is that search's graph from it
  (`shared-graph`), complete however many states it has, rather than one of its own cut
  at `max-states`."
  (:require [clojure.string :as str]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-route :refer [entry-type]]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.check-scope :as scope]
            [writ.spec.action :as action]
            [writ.spec.action-live :as action-live]
            [writ.spec.env-graph :as env]
            [writ.spec.lasso :as ls :refer [enabled? fair-part loop-edges path positions-of sccs]]
            [writ.spec.liveness-forms :as forms]
            [writ.spec.model-check :as mc]
            [writ.spec.model-search :as ms]
            [writ.spec.state-search :as ss]
            [writ.spec.vars :as vars]
            [writ.spec.surface :refer [registry]]
            [writ.trace :as trace]))

;; --- what a spec declares -----------------------------------------------------------------

(defn properties
  "The `temporal` properties of e."
  [e]
  (vec (:behaviour-temporals e)))

(defn property
  "Property nm (a symbol or its name) of e."
  [e nm]
  (some #(when (= (str nm) (str (:name %))) %) (properties e)))

(defn fairness
  "The fairness property p assumes: the spec's `fair` forms, its `on` events' :fair, and
  p's own :fair."
  [e p]
  (vec (concat (:behaviour-fair e) (forms/event-fairness (env/ons e)) (:fair p))))

(defn- steps-of [e] (set (map first (:behaviour-graph e))))

(defn- outs-of [e] (set (for [[_ edges] (:behaviour-graph e), [_ t] edges :when (keyword? t)] t)))

(defn- events-of [e] (set (map second (env/env-edges e))))

(defn- action-errors
  "What is wrong with action a of e, at where."
  [e where a]
  (let [steps (steps-of e)
        evs (set (env/env-edges e))]
    (cond
      (:or a) (mapcat #(action-errors e where %) (:or a))
      (:step a) (cond (not (contains? steps (:step a))) [(str where " names `" (:step a) "`, which is no step of the graph")]
                      (env/wait-step? e (:step a)) [(str where " names `" (:step a) "`, a wait step, which has no code; name its events")])
      (:at a) (when-not (some (fn [[s ev]] (and (= s (:at a)) (= ev (:event a)))) evs)
                [(str where " names " (:event a) " at `" (:at a) "`, which no `on` brings there")])
      :else (when-not (contains? (events-of e) (:event a))
              [(str where " names " (:event a) ", which no `on` brings")]))))

(defn- pred-errors [e where p]
  (cond
    (:or p) (mapcat #(pred-errors e where %) (:or p))
    (:and p) (mapcat #(pred-errors e where %) (:and p))
    (:not p) (pred-errors e where (:not p))
    (:of p) (pred-errors e where (:of p))
    (:enabled p) (action-errors e where (:enabled p))
    (:step p) (when-not (contains? (steps-of e) (:step p))
                [(str where " names `" (:step p) "`, which is no step of the graph")])
    (:out p) (when-not (contains? (outs-of e) (:out p))
               [(str where " names " (:out p) ", which is no outcome in :out the graph reaches")])))

(defn- pred-arity [f] (when (and (seq? f) (contains? '#{fn fn*} (first f)) (vector? (second f))) (count (second f))))

(defn- state-preds
  "The predicate forms, (fn ..), of property p's state predicates and its :within."
  [p]
  (let [{:keys [p q rs]} (:formula p)]
    (for [x (cons (:within p) (cons q (cond-> (vec rs) p (conj p))))
          node (tree-seq map? #(concat (:or %) (:and %) (keep % [:not :of])) x)
          :when (and (map? node) (:pred node))]
      (:pred node))))

(defn errors
  "What is wrong with e's fairness and properties, as messages."
  [e]
  (let [ps (properties e)]
    (vec (concat
           (for [[n k] (frequencies (map :name ps)) :when (< 1 k)]
             (str "temporal `" n "` is declared more than once"))
           (mapcat #(action-errors e (str "`fair " (name (:kind %)) " " (pr-str (:form %)) "`") (:action %))
                   (:behaviour-fair e))
           (for [p ps
                 msg (concat
                       (mapcat #(action-errors e (str "temporal `" (:name p) "`'s :fair") (:action %)) (:fair p))
                       (let [{:keys [p q rs]} (:formula p)]
                         (mapcat #(pred-errors e (str "temporal `" (:name p) "`") %) (cons q (cond-> rs p (conj p)))))
                       (when (:within p) (pred-errors e (str "temporal `" (:name p) "`'s :within") (:within p)))
                       (when (:via p) (action-errors e (str "temporal `" (:name p) "`'s :via") (:via p)))
                       (for [i (:invariants p) :when (not (some #(= i (:name %)) (:behaviour-invariants e)))]
                         (str "temporal `" (:name p) "`'s :invariant names `" i "`, which is no invariant of the spec"))
                       (when (and (empty? (:behaviour-vars e))
                                  (or (and (action/kind? (get-in p [:formula :kind])) (action/reads-vars? (:formula p)))
                                      (some #(= 2 (pred-arity %)) (state-preds p))))
                         [(str "temporal `" (:name p) "` reads the vars, (fn [s s' v v'] ..) or (fn [s v] ..), "
                               "but the spec declares none")]))]
             msg)))))

;; --- the state graph ------------------------------------------------------------------------

(def max-states
  "The most states the search explores from one input; past them a lasso among the states
  explored is still a violation, and none leaves the property tested within the bound.
  A law's trials search from a thousand inputs, so the bound is kept small."
  1000)

(defn end-node? [n] (= ::end (first n)))

(defn- move-node [s {:keys [ps to]}]
  (let [o (first ps)]
    {:to (vec to)
     :label (if (:env o) [:event s (:outcome o) (:with o)] [:step s])
     :ps ps}))

(defn- end-move
  "Move m of the env search, its end ([::end out v], none for the search) a state of the
  shared search: [::end [out v]]."
  [m]
  (if (:to m)
    m
    (let [l (peek (:ps m))] (assoc m :to [::end [(:out l) (:v l)]]))))

(defn- node-of
  "The node of the shared search's [step value nil] k: [step value], or [::end out v]."
  [[s v]]
  (if (= ::end s) (into [::end] v) [s v]))

(defn- var-node
  "The node of a state of a spec with vars, step s (an outcome in :out where the run
  ended) entered on value x with vars vs: [s x vs], or [::end out x vs]."
  [s x vs]
  (if (keyword? s) [::end s x vs] [s x vs]))

(defn- with-vars-at
  "Positions ps, each with the vars vs on it by name, as a trace's states carry them."
  [ps vs]
  (mapv #(into % (for [[k v] vs] [(symbol (name k)) v])) ps))

(defn- var-state-graph
  "state-graph of a spec with vars, machine m: each state [step value vars], the vars
  set before a step's code runs and read after it (writ.spec.model-search/moves-of),
  from x with the vars as the target's source gives them."
  [spec-ns m x depth]
  (let [e (get @registry (symbol spec-ns))
        refs (vars/refs-of e)
        vs0 (try (ms/initial-vars e) (catch clojure.lang.ExceptionInfo t t))]
    (if (instance? Throwable vs0)
      {:open (ex-message vs0)}
      (let [moves (fn [s v] (ms/moves-of m refs depth s v))
            r (ss/search {:entry (:entry m) :x [x vs0] :moves moves :wait? (constantly false)
                          :graph? true :all-moves? true :max-states max-states})
            {:keys [order] mvs :moves} (:graph r)
            node (fn [[s [y vs]]] (var-node s y vs))
            start-ps (with-vars-at [{:kind :step :step (:entry m) :v x}] vs0)]
        (if (and (= :open (:verdict r)) (not (:cap r)))
          {:open (:why r)}
          (cond-> {:init (var-node (:entry m) x vs0)
                   :order (mapv node order)
                   :succ (into {} (for [k order :let [mv (get mvs k)]]
                                    [(node k) (if (= :stuck mv)
                                                []
                                                (mapv (fn [{:keys [ps to]}]
                                                        (let [[s' [y vs]] to]
                                                          (move-node (first k) {:ps ps :to (var-node s' y vs)})))
                                                      mv))]))
                   :start-ps start-ps}
            (:cap r) (assoc :open (:why r))))))))

(defn- same-code?
  "Did model check graph g of spec e run the code the target and fs (name -> fn) hold
  now, with a nested spec's run as deep as depth?"
  [e g depth fs]
  (and (= (:code g) (ms/code-of (:target e)))
       (every? (fn [[nm f]] (identical? f (get (:code g) (symbol nm)))) fs)
       ;; the depth bounds only a nested spec's run
       (or (= depth (:depth g)) (not-any? bgraph/nested? (map first (:behaviour-graph e))))))

(defn- reached-ids
  "The ids of model check graph g's states reached from states roots, breadth first."
  [g roots]
  (loop [q (into clojure.lang.PersistentQueue/EMPTY roots) seen (set roots) out []]
    (if-let [i (peek q)]
      (let [mv (nth (:moves g) i)
            ws (if (sequential? mv) (distinct (remove seen (map :to mv))) [])]
        (recur (into (pop q) ws) (into seen ws) (conj out i)))
      out)))

(defn model-graph
  "Model check graph g's states reached from states roots (ids) as a state graph's
  nodes and moves, every move of its search kept (several to one state apart) and, in
  a spec with vars, the vars in each node and on each position: {:order [node ..] :succ
  {node [{:to :label :ps}]} :node (fn [id] node) :at (fn [id] position)}, :at the
  position of entering state id.  States the model check tells apart that = does not
  are one node, as a search of its own has them: the first one reached."
  [g roots]
  (let [vars? (seq (:vars g))
        st (:states g)
        node (fn [{:keys [step value vars]}]
               (if vars? (var-node step value vars) (if (keyword? step) [::end step value] [step value])))
        on (fn [ps {:keys [vars]}] (if vars? (with-vars-at ps vars) ps))
        ids (reached-ids g roots)
        first-of (reduce (fn [m i] (let [n (node (nth st i))] (if (contains? m n) m (assoc m n i)))) {} ids)
        moves (fn [i] (let [mv (nth (:moves g) i)]
                        (if (= :stuck mv)
                          []
                          (mapv (fn [{:keys [to ps]}]
                                  (let [w (nth st to)]
                                    (move-node (:step (nth st i)) {:ps (on ps w) :to (node w)})))
                                mv))))]
    {:order (vec (distinct (map #(node (nth st %)) ids)))
     :succ (into {} (for [[n i] first-of :when (some? (nth (:moves g) i))] [n (moves i)]))
     :node #(node (nth st %))
     :at (fn [i] (let [{:keys [step value] :as w} (nth st i)]
                   (first (on [(if (keyword? step) {:kind :end :out step :v value} {:kind :step :step step :v value})] w))))}))

(defn shared-graph
  "The state graph from x (as state-graph gives it) that the model check of spec-ns's
  spec e found, when e asks for one, its search saw every reachable state, x is one of
  its inputs, and the code it ran is the code fs and the target hold now (and a nested
  spec's run had the same depth); else nil.  Its nodes are the model check's states
  reached from x, each move of the search kept, so however many there are the graph is
  complete."
  [spec-ns e x depth fs]
  (when (mc/declared? e)
    (let [g (mc/search spec-ns e)
          complete? (not (or (:refused g) (mc/bound g) (= :found (get-in g [:termination :kind]))))]
      (when (and complete? (:moves g) (same-code? e g depth fs))
        (let [k (ms/state-key x)]
          (when-let [root (first (filter #(= k (ms/state-key (:value (nth (:states g) %)))) (:init g)))]
            (let [{:keys [order succ node at]} (model-graph g [root])]
              {:init (node root) :order order :succ succ
               :start-ps [(assoc (at root) :v x)] :shared :model-check})))))))

(defn state-graph
  "Every state a behaviour of spec-ns's graph reaches from x, each step in fs (name ->
  fn) run as that fn: {:init node :order [node ..] (breadth first) :succ {node [{:to
  :label :ps}]} :start-ps [position]}, a node [step value] or [::end outcome value], a
  label [:step s] or [:event s ev]; or {:open why}.  Past `max-states` the graph is
  partial, :open among its keys: the states it reached and did not explore have no :succ,
  and are not in :order.  The search is writ.spec.state-search's, the model checker's."
  [spec-ns x depth fs]
  (let [m (reduce (fn [m [s f]] (assoc-in m [:steps (symbol s) :run] f))
                  (brun/machine-of (symbol spec-ns) (get @registry (symbol spec-ns)) #{}) fs)]
    (if (seq (:vars m))
      (var-state-graph spec-ns m x depth)
      (let [init [(:entry m) x]
            moves (fn [s v] (if (= ::end s)
                              []
                              (let [ms (brun/env-moves m depth s v)]
                                (if (= :stuck ms) ms (mapv end-move ms)))))
            r (ss/search {:entry (:entry m) :x x :moves moves :wait? (constantly false)
                          :graph? true :all-moves? true :max-states max-states})
            {:keys [order] ms :moves} (:graph r)
            start-ps [{:kind :step :step (:entry m) :v x}]]
        (if (and (= :open (:verdict r)) (not (:cap r)))
          {:open (:why r)}
          (cond-> {:init init
                   :order (mapv node-of order)
                   :succ (into {} (for [k order :let [mv (get ms k)]]
                                    [(node-of k) (if (= :stuck mv)
                                                   []
                                                   (mapv #(move-node (first k) (update % :to node-of)) mv))]))
                   :start-ps start-ps}
            (:cap r) (assoc :open (:why r))))))))

;; --- actions, fairness, predicates ----------------------------------------------------------

(def takes?
  "Is a step labelled l one of action a's (writ.spec.lasso/takes?)?"
  ls/takes?)

(defn holds?
  "Does state predicate p hold at node n of g, preds of spec-ns?"
  [spec-ns g p [s v :as n]]
  (cond
    (:or p) (boolean (some #(holds? spec-ns g % n) (:or p)))
    (:and p) (every? #(holds? spec-ns g % n) (:and p))
    (:not p) (not (holds? spec-ns g (:not p) n))
    (:enabled p) (enabled? g (:enabled p) n)
    (:of p) (and (holds? spec-ns g (:of p) n) (holds? spec-ns g {:pred (:pred p)} n))
    ;; a predicate of the value, or (fn [s v] ..) of the value and the vars
    (:pred p) (boolean (try (let [f (brun/pred-fn (symbol spec-ns) (:pred p))]
                              (if (= 2 (pred-arity (:pred p)))
                                (f (action/value-of n) (action/vars-of n))
                                (f (action/value-of n))))
                            (catch Throwable _ false)))
    (:step p) (and (not (end-node? n)) (= (:step p) s))
    (:out p) (and (end-node? n) (= (:out p) v))))


(defn- negation
  "What the search for a violation of formula keeps and starts from: {:keep pred :roots
  [node ..] :via-root? b}, the roots in breadth-first order."
  [spec-ns g {:keys [kind p q rs]}]
  (let [hq #(holds? spec-ns g q %)
        ;; a state the search reached and did not explore is in no cycle it knows of
        keep #(and (contains? (:succ g) %) (not (hq %)))]
    (case kind
      :eventually {:keep keep :roots (if (keep (:init g)) [(:init g)] [])}
      :leads-to {:keep keep :roots (filterv #(and (holds? spec-ns g p %) (keep %)) (:order g)) :via-root? true}
      :infinitely-often {:keep keep :roots (filterv keep (:order g)) :via-root? true}
      ;; whenever each r recurs from some point on, q follows: a fair cycle of ¬q visiting each r
      :recurrent-leads-to {:keep keep :roots (filterv keep (:order g)) :via-root? true
                           :musts (mapv (fn [r] #(holds? spec-ns g r %)) rs)}
      ;; ◇□q: a fair cycle anywhere that visits a ¬q state
      :eventually-always {:keep #(contains? (:succ g) %) :roots (:order g) :via-root? true
                          :musts [#(not (hq %))]})))

(defn- finite-violation
  "The verdict on an invariant (always q) or a stability (always (=> p (always q))) of f:
  the shortest run to the state that breaks it."
  [spec-ns g {:keys [kind p q]} n]
  (let [hp #(holds? spec-ns g p %) hq #(holds? spec-ns g q %)
        eds (if (= :stable kind)
              (ls/once-then-path g hp hq)
              (when-let [bad (first (remove hq (:order g)))]
                (path g (:init g) #(= bad %) (constantly true))))]
    (if eds
      {:verdict :violated :states n :positions (into (:start-ps g) (positions-of eds))}
      {:verdict :holds :states n})))

(defn violation
  "The search's verdict on property prop (parsed, with the spec's fairness fs) over g:
  {:verdict :holds :states n} or {:verdict :violated :states n :positions :loop}."
  [spec-ns g prop fs]
  (let [f (:formula prop)
        n (count (:order g))]
    (cond
      (= :action-recurrent (:kind f))
      (assoc (action-live/violation g f fs #(brun/pred-fn (symbol spec-ns) %)) :states n)
      (action/kind? (:kind f))
      (assoc (action/violation g f fs (action/step-ok-fn f #(brun/pred-fn (symbol spec-ns) %))
                               #(holds? spec-ns g (:q f) %))
             :states n)
      (contains? #{:always :stable} (:kind f))
      (finite-violation spec-ns g f n)
      :else
      (let [{:keys [keep roots via-root? musts]} (negation spec-ns g f)
            succs (fn [x] (map :to (get-in g [:succ x])))
            found (some (fn [[r c]] (when-let [part (fair-part g fs c musts)] [r part]))
                        (sccs roots succs keep))]
        (if-let [[r part] found]
          (let [in-part (set (:nodes part))
                to-root (if via-root? (path g (:init g) #(= r %) (constantly true)) [])
                into-part (path g r in-part keep)
                stem (into to-root into-part)
                c0 (if (seq stem) (:to (peek stem)) r)]
            (assoc (ls/lasso g stem (loop-edges g part c0)) :verdict :violated :states n))
          {:verdict :holds :states n})))))

;; --- the check, per input ---------------------------------------------------------------------

(def ^:private searched (atom {}))

(def ^:private last-graph
  "The last graph searched, [key graph]: a spec's properties search the same graph from
  the same input one after another."
  (atom nil))

(defn- graph-of [spec-ns x depth fs]
  (let [k [spec-ns x depth fs]
        cache (or (scope/cache ::last-graph nil) last-graph)
        [k' g] @cache]
    (if (= k k')
      g
      (let [g (or (shared-graph spec-ns (get @registry (symbol spec-ns)) x depth fs)
                  (state-graph spec-ns x depth fs))]
        (reset! cache [k g])
        g))))

(defn- verdicts
  "The verdicts searched so far: the running check's (writ.spec.check-scope), else the
  process's."
  []
  (or (scope/cache ::searched {}) searched))

(defn search
  "The verdict on spec-ns's property nm from input x (violation), or {:verdict :open
  :why ..}; fs steps run as other fns, as a law over runs hands them."
  [spec-ns nm x depth fs]
  (let [k [spec-ns (str nm) x depth fs]]
    (or (get @(verdicts) k)
        (let [e (get @registry (symbol spec-ns))
              p (property e nm)
              g (graph-of spec-ns x depth fs)
              r (cond
                  (not (:succ g)) {:verdict :open :why (:open g)}
                  ;; past max-states, a lasso among the states explored is still a real
                  ;; one; none there leaves the property tested within the bound
                  (:open g) (let [v (violation spec-ns g p (fairness e p))]
                              (if (= :violated (:verdict v)) v (assoc v :verdict :bounded :why (:open g))))
                  :else (cond-> (violation spec-ns g p (fairness e p))
                          ;; complete: the model check's search, from this input
                          (:shared g) (assoc :shared (:shared g))))]
          (let [cache (verdicts)] (when (< (count @cache) 4096) (swap! cache assoc k r)))
          r))))

(defn lasso-trace
  "The violation of property nm from x as a writ.trace: the lasso (:loop), or for an
  invariant the run to the state that breaks it; nil when it holds or is open."
  [spec-ns nm x depth]
  (let [r (search spec-ns nm x depth {})
        e (get @registry (symbol spec-ns))]
    (when (= :violated (:verdict r))
      (trace/trace (cond-> {:source :search :kind (if (:loop r) :lasso :run) :spec (symbol spec-ns) :in x
                            :property (symbol (str nm)) :states (:states r) :reachable true
                            :fair (mapv (fn [f] [(:kind f) (:form f)]) (fairness e (property e nm)))}
                     (= :end (:kind (peek (:positions r)))) (assoc :end [(:out (peek (:positions r))) (:v (peek (:positions r)))])
                     ;; the step that breaks an action property: the two states it relates
                     (:step r) (assoc :breaks (let [[u w] (:step r)]
                                                (cond-> {:before (action/value-of u) :after (action/value-of w)}
                                                  (action/vars-of u) (assoc :vars {:before (action/vars-of u) :after (action/vars-of w)})))))
                   (trace/states-of (:positions r))
                   {:loop (:loop r) :vars (mapv first (:behaviour-vars e))}))))

(defn holds-from?
  "In a law: does every fair behaviour of spec-ns's graph from x meet property nm?
  Searched: past `max-states`, no fair lasso among the states explored is true, the law
  tested within that bound; a search that cannot run at all throws, and the law is
  inconclusive."
  [spec-ns nm x depth fs & _uses]
  (let [r (search spec-ns nm x depth fs)]
    (case (:verdict r)
      (:holds :bounded) true
      :violated false
      (throw (ex-info (str "from " (pr-str x) " it " brun/search-cut-off-note ": " (:why r))
                      {:writ/cut-off true})))))

(defn- step-fns [e]
  (into {} (for [st (sort (bgraph/step-fns e))] [(str st) st])))

(defn law-name [gname p] (symbol (str gname "#temporal:" (:name p))))

(defn laws
  "The laws of e's properties, one each, `g#temporal:name`, over the inputs :in gives."
  [spec-ns e gname depth us]
  (vec (for [p (properties e)]
         {:name (law-name gname p)
          :oid (str "behaviour." gname ".temporal." (:name p))
          :walked "a search of every state its fair behaviours reach"
          :run-of {:spec spec-ns :depth depth :temporal (str (:name p))}
          :prop (list 'forall ['in (entry-type e)]
                      (list `holds-from? (str spec-ns) (str (:name p)) 'in depth (step-fns e) us))
          :explain (if (= :always-action (get-in p [:formula :kind]))
                     ;; a step that breaks it does so whatever the fairness
                     (str "a step a behaviour reaches breaks `" (:name p) "`, " (pr-str (:form p)))
                     (str "a fair behaviour breaks `" (:name p) "`, " (pr-str (:form p))
                          (let [fs (fairness e p)]
                            (if (seq fs)
                              (str ", under " (str/join ", " (map #(str (name (:kind %)) " " (pr-str (:form %))) fs)))
                              ", with no fairness, so a behaviour may stutter forever at any state"))))})))
