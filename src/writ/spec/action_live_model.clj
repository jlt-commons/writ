(ns writ.spec.action-live-model
  "□◇⟨A⟩_v (writ.spec.action-live) in a spec that asks for a model check
  (writ.spec.model-check): the lasso search over the model check's state graph, every
  state its runs reach from all of its initial states, where the temporal law's search
  starts from one input at a time and stops at writ.spec.liveness/max-states.

  A fair lasso there is a violation, shown as its trace.  None, over a search that saw
  every reachable state, is a decision of the untrusted search alone: the property stays
  :tested, with the number of states searched, unless its rank proves it
  (writ.spec.action-live-rank).  The search is the one writ.spec.action-live runs, over
  this graph from a root whose steps are the initial states."
  (:require [writ.spec.action :as action]
            [writ.spec.action-live :as al]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.liveness :as lv]
            [writ.spec.model-check :as mc]
            [writ.trace :as trace]))

(def ^:private root [::root nil])

(defn state-graph
  "Model-check graph g (writ.spec.model-search/explore) as writ.spec.liveness's state
  graph (writ.spec.liveness/model-graph, every move of the search), its first state a
  root that steps to each initial state."
  [g]
  (let [{:keys [order succ node at merged?]} (lv/model-graph g (:init g))]
    {:init root :merged? merged?
     :order (into [root] order)
     :succ (assoc succ root (mapv (fn [i] {:to (node i) :label [:root] :ps [(at i)]}) (:init g)))
     :start-ps []}))

(defn search
  "The verdict of the lasso search for □◇⟨A⟩_v property p of spec-ns's e over its model
  check's graph: {:verdict :holds :states n}, {:verdict :violated :states n :trace t}, or
  {:verdict :open :why ..} when the model check refused or did not see every state."
  [spec-ns e p]
  (let [g (mc/search spec-ns e)]
    (cond
      (:refused g) {:verdict :open :why (str "the model check refused: " (:refused g))}
      (mc/bound g) {:verdict :open :why (str "the model check's search is cut: " (:why (mc/bound g)))}
      (= :found (get-in g [:termination :kind])) {:verdict :open :why "the model check's search stopped at a state that breaks an invariant"}
      (:merged? (state-graph g))
      {:verdict :open :why (str "two states the model check tells apart are one value to = (a vector and a list, "
                                "0.0 and -0.0), and the graph's nodes are values")}
      :else
      (let [sg (state-graph g)
            pred-fn #(brun/pred-fn (symbol spec-ns) %)
            goal? (al/goal-fn (:formula p) pred-fn)
            r (action/violation sg {:kind :action-infinitely-often} (lv/fairness e p)
                                (fn [u w] (not (goal? u w))) #(= root %))
            n (count (:states g))]
        (if (= :violated (:verdict r))
          {:verdict :violated :states n
           :trace (trace/trace {:source :model-check :kind :lasso :spec (symbol spec-ns) :property (:name p)
                                :states n :reachable true
                                :fair (mapv (fn [f] [(:kind f) (:form f)]) (lv/fairness e p))}
                               (trace/states-of (:positions r))
                               {:loop (:loop r)})}
          {:verdict :holds :states n})))))

(defn with-model-check
  "Summary s of □◇⟨A⟩_v property p, with what the lasso search over the model check's
  graph found, in a spec that asks for a model check; s as it is otherwise."
  [spec-ns e p s]
  (if-not (and (mc/declared? e) (= :action-recurrent (get-in p [:formula :kind])))
    s
    (let [r (search spec-ns e p)]
      (case (:verdict r)
        :violated (assoc s :verdict :violated :trace (:trace r) :model-states (:states r))
        :holds (cond-> (assoc s :model-states (:states r))
                 (not= :proved (:verdict s))
                 (update :reasons conj (str "no fair lasso among the " (:states r)
                                            " states the model check reached: searched, not proved")))
        (cond-> s (not= :proved (:verdict s)) (update :reasons conj (:why r)))))))
