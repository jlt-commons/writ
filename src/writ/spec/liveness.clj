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

  The search (`state-graph`) is writ.spec.env-run's: every state from one input, each
  event with every value of its parameters, the steps' code run as it is, at most
  `max-states`.  A property's violation is a fair cycle, found as TLC and Veil find one,
  over the strongly connected components of the states its negation keeps:

    (eventually q)        the states ¬q reached from the first through ¬q only
    (leads-to p q)        the states ¬q reached through ¬q from a p ∧ ¬q one
    (infinitely-often q)  the states ¬q reached through ¬q from any one
    (always p)            no cycle: the first state reached where p fails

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
  state steps back to it), :meta :kind :lasso :reachable true."
  (:require [clojure.string :as str]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-route :refer [entry-type]]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.env-graph :as env]
            [writ.spec.liveness-forms :as forms]
            [writ.spec.state-search :as ss]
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
                       (let [{:keys [p q]} (:formula p)]
                         (concat (when p (pred-errors e (str "temporal `" (:name p) "`") p))
                                 (pred-errors e (str "temporal `" (:name p) "`") q)))
                       (when (:within p) (pred-errors e (str "temporal `" (:name p) "`'s :within") (:within p)))
                       (when (:via p) (action-errors e (str "temporal `" (:name p) "`'s :via") (:via p)))
                       (when (seq (:behaviour-vars e))
                         [(str "temporal `" (:name p) "`: a spec with vars, whose states the search does not keep, is not built")]))]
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
     :label (if (:env o) [:event s (:outcome o)] [:step s])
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
      {:open "the spec has vars, which the search does not keep in its states"}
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

(defn takes?
  "Is a step labelled l one of action a's?"
  [a [k s ev :as l]]
  (cond (:or a) (boolean (some #(takes? % l) (:or a)))
        (:step a) (and (= :step k) (= (:step a) s))
        (:at a) (and (= :event k) (= (:at a) s) (= (:event a) ev))
        :else (and (= :event k) (= (:event a) ev))))

(defn enabled?
  "Is ⟨a⟩_v enabled at node n of g: a step of a from n to another state?"
  [g a n]
  (boolean (some (fn [{:keys [to label]}] (and (not= to n) (takes? a label))) (get-in g [:succ n]))))

(defn holds?
  "Does state predicate p hold at node n of g, preds of spec-ns?"
  [spec-ns g p [s v :as n]]
  (cond
    (:or p) (boolean (some #(holds? spec-ns g % n) (:or p)))
    (:and p) (every? #(holds? spec-ns g % n) (:and p))
    (:not p) (not (holds? spec-ns g (:not p) n))
    (:enabled p) (enabled? g (:enabled p) n)
    (:of p) (and (holds? spec-ns g (:of p) n) (holds? spec-ns g {:pred (:pred p)} n))
    (:pred p) (boolean (try ((brun/pred-fn (symbol spec-ns) (:pred p)) (if (end-node? n) (nth n 2) v))
                            (catch Throwable _ false)))
    (:step p) (and (not (end-node? n)) (= (:step p) s))
    (:out p) (and (end-node? n) (= (:out p) v))))

;; --- strongly connected components and fair ones -------------------------------------------

(defn- tarjan-visit
  "Tarjan's state t with node n entered: indexed, on the stack."
  [t n]
  (let [i (:counter t)]
    (-> t (assoc-in [:index n] i) (assoc-in [:low n] i) (update :counter inc)
        (update :stack conj n) (update :on conj n))))

(defn- tarjan-close
  "Tarjan's state t once node n's successors are done: its component popped when n is its
  root (found from root r)."
  [t n r]
  (if (= (get-in t [:low n]) (get-in t [:index n]))
    (let [st (:stack t)
          i (loop [i (dec (count st))] (if (= (nth st i) n) i (recur (dec i))))
          c (subvec st i)]
      (-> t (assoc :stack (subvec st 0 i)) (update :on #(reduce disj % c)) (update :out conj [r c])))
    t))

(defn- tarjan-from
  "Tarjan's state t with the search from root r done, iteratively: work holds [node
  successors-left] frames."
  [t r succs keep]
  (let [frame (fn [n] [n (filterv keep (succs n))])]
    (loop [t (tarjan-visit t r) work [(frame r)]]
      (if-let [[n ws] (peek work)]
        (if-let [w (first ws)]
          (let [work (conj (pop work) [n (subvec ws 1)])]
            (cond (not (contains? (:index t) w)) (recur (tarjan-visit t w) (conj work (frame w)))
                  ((:on t) w) (recur (update-in t [:low n] min (get-in t [:index w])) work)
                  :else (recur t work)))
          (let [work (pop work)
                t (tarjan-close t n r)
                t (if-let [[p] (peek work)] (update-in t [:low p] min (get-in t [:low n])) t)]
            (recur t work)))
        t))))

(defn sccs
  "The strongly connected components of the graph succs (node -> [node]) restricted to
  keep, from roots in order, as Tarjan's search completes them: [[root component] ..],
  root the root whose search found it."
  [roots succs keep]
  (:out (reduce (fn [t r]
                  (if (and (keep r) (not (contains? (:index t) r)))
                    (tarjan-from t r succs keep)
                    t))
                {:index {} :low {} :on #{} :stack [] :out [] :counter 0}
                roots)))

(defn- taken-edge
  "A step of action a inside component cs (a set) that changes the state, [u edge], or nil."
  [g a cs]
  (first (for [u (sort-by pr-str cs)
               {:keys [to label] :as ed} (get-in g [:succ u])
               :when (and (contains? cs to) (not= to u) (takes? a label))]
           [u ed])))

(defn fair-part
  "The fair part of component c of g under fairness fs: {:nodes [..] :edges [[u edge] ..]},
  the states a fair loop may visit and a step of each fairness its taking satisfies, or
  nil.  A weak fairness enabled throughout and never taken leaves none; a strong one
  enabled somewhere and never taken leaves the component without the states it is enabled
  at, searched again."
  [g fs c]
  (let [cs (set c)
        checks (for [f fs
                     :let [t (taken-edge g (:action f) cs)
                           en (filter #(enabled? g (:action f) %) c)]]
                 (cond t {:ok true :edge t}
                       (= :weak (:kind f)) (if (= (count en) (count c)) {:weak-fails true} {:ok true})
                       (empty? en) {:ok true}
                       :else {:strong-drop (set en)}))]
    (cond
      (some :weak-fails checks) nil
      (every? :ok checks) {:nodes c :edges (vec (distinct (keep :edge checks)))}
      :else (let [drop (:strong-drop (first (filter :strong-drop checks)))
                  rest-nodes (vec (remove drop c))
                  keep (set rest-nodes)
                  succs (fn [n] (map :to (get-in g [:succ n])))]
              (some (fn [[_ c']] (fair-part g fs c')) (sccs rest-nodes succs keep))))))

;; --- the lasso ------------------------------------------------------------------------------

(defn- path-to
  "The edges from the start to node m, by parent (node -> [prev edge])."
  [parent m]
  (loop [m m acc ()]
    (if-let [[prev ed] (get parent m)] (recur prev (cons ed acc)) (vec acc))))

(defn- path
  "The edges of a shortest path in g from node a to one for which goal holds, through
  nodes keep holds of (a too): [edge ..] (empty when goal holds of a), or nil."
  [g a goal keep]
  (if (goal a)
    []
    (loop [q (conj clojure.lang.PersistentQueue/EMPTY a) parent {a nil}]
      (when-let [n (peek q)]
        (let [eds (filter #(and (keep (:to %)) (not (contains? parent (:to %)))) (get-in g [:succ n]))
              parent (into parent (map (fn [ed] [(:to ed) [n ed]]) eds))
              hit (first (filter #(goal (:to %)) eds))]
          (if hit
            (path-to parent (:to hit))
            (recur (into (pop q) (map :to eds)) parent)))))))

(defn- loop-edges
  "Edges of a loop from c0 round part (fair-part) and back: through each of its edges and
  every one of its states; [] for a state alone that stutters."
  [g {:keys [nodes edges]} c0]
  (let [in? (set nodes)
        go (fn [[acc cur] target-pred]
             (let [p (path g cur target-pred in?)]
               [(into acc p) (if (seq p) (:to (peek p)) cur)]))
        [acc cur] (reduce (fn [st [u ed]]
                            (let [[acc _] (go st #(= u %))]
                              [(conj acc ed) (:to ed)]))
                          [[] c0] edges)
        visited (atom (into #{c0} (map :to acc)))
        [acc cur] (reduce (fn [st w] (if (@visited w)
                                       st
                                       (let [r (go st #(= w %))]
                                         (swap! visited into (map :to (first r)))
                                         r)))
                          [acc cur] nodes)]
    (if (and (empty? acc) (= cur c0))
      []
      (first (if (= cur c0) [acc cur] (go [acc cur] #(= c0 %)))))))

(defn- positions-of [edges] (vec (mapcat :ps edges)))

(defn- lasso
  "The lasso of a violation: stem edges to c0, then the loop's edges back to it, as
  {:positions [..] :loop i}, i the index of c0's state."
  [g stem loop-eds]
  (let [pre (into (:start-ps g) (positions-of stem))
        lp (positions-of loop-eds)]
    {:positions (into pre (butlast lp)) :loop (dec (count pre))}))

(defn- negation
  "What the search for a violation of formula keeps and starts from: {:keep pred :roots
  [node ..] :via-root? b}, the roots in breadth-first order."
  [spec-ns g {:keys [kind p q]}]
  (let [hq #(holds? spec-ns g q %)
        ;; a state the search reached and did not explore is in no cycle it knows of
        keep #(and (contains? (:succ g) %) (not (hq %)))]
    (case kind
      :eventually {:keep keep :roots (if (keep (:init g)) [(:init g)] [])}
      :leads-to {:keep keep :roots (filterv #(and (holds? spec-ns g p %) (keep %)) (:order g)) :via-root? true}
      :infinitely-often {:keep keep :roots (filterv keep (:order g)) :via-root? true})))

(defn violation
  "The search's verdict on property prop (parsed, with the spec's fairness fs) over g:
  {:verdict :holds :states n} or {:verdict :violated :states n :positions :loop}."
  [spec-ns g prop fs]
  (let [f (:formula prop)
        n (count (:order g))]
    (if (= :always (:kind f))
      (if-let [bad (first (remove #(holds? spec-ns g (:q f) %) (:order g)))]
        {:verdict :violated :states n
         :positions (into (:start-ps g) (positions-of (path g (:init g) #(= bad %) (constantly true))))}
        {:verdict :holds :states n})
      (let [{:keys [keep roots via-root?]} (negation spec-ns g f)
            succs (fn [x] (map :to (get-in g [:succ x])))
            found (some (fn [[r c]] (when-let [part (fair-part g fs c)] [r part]))
                        (sccs roots succs keep))]
        (if-let [[r part] found]
          (let [in-part (set (:nodes part))
                to-root (if via-root? (path g (:init g) #(= r %) (constantly true)) [])
                into-part (path g r in-part keep)
                stem (into to-root into-part)
                c0 (if (seq stem) (:to (peek stem)) r)]
            (assoc (lasso g stem (loop-edges g part c0)) :verdict :violated :states n))
          {:verdict :holds :states n})))))

;; --- the check, per input ---------------------------------------------------------------------

(def ^:private searched (atom {}))

(def ^:private last-graph
  "The last graph searched, [key graph]: a spec's properties search the same graph from
  the same input one after another."
  (atom nil))

(defn- graph-of [spec-ns x depth fs]
  (let [k [spec-ns x depth fs]
        [k' g] @last-graph]
    (if (= k k')
      g
      (let [g (state-graph spec-ns x depth fs)]
        (reset! last-graph [k g])
        g))))

(defn search
  "The verdict on spec-ns's property nm from input x (violation), or {:verdict :open
  :why ..}; fs steps run as other fns, as a law over runs hands them."
  [spec-ns nm x depth fs]
  (let [k [spec-ns (str nm) x depth fs]]
    (or (get @searched k)
        (let [e (get @registry (symbol spec-ns))
              p (property e nm)
              g (graph-of spec-ns x depth fs)
              r (cond
                  (not (:succ g)) {:verdict :open :why (:open g)}
                  ;; past max-states, a lasso among the states explored is still a real
                  ;; one; none there leaves the property tested within the bound
                  (:open g) (let [v (violation spec-ns g p (fairness e p))]
                              (if (= :violated (:verdict v)) v (assoc v :verdict :bounded :why (:open g))))
                  :else (violation spec-ns g p (fairness e p)))]
          (when (< (count @searched) 4096) (swap! searched assoc k r))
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
                     (= :end (:kind (peek (:positions r)))) (assoc :end [(:out (peek (:positions r))) (:v (peek (:positions r)))]))
                   (trace/states-of (:positions r))
                   {:loop (:loop r)}))))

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
          :explain (str "a fair behaviour breaks `" (:name p) "`, " (pr-str (:form p))
                        (let [fs (fairness e p)]
                          (if (seq fs)
                            (str ", under " (str/join ", " (map #(str (name (:kind %)) " " (pr-str (:form %))) fs)))
                            ", with no fairness, so a behaviour may stutter forever at any state")))})))
