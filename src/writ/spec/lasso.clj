(ns writ.spec.lasso
  "The graph side of writ.spec.liveness's search, over a state graph {:init :order :succ
  :start-ps} (writ.spec.liveness/state-graph): which steps an action takes and where it is
  enabled, the strongly connected components (Tarjan), the fair part of one under a
  fairness (Emerson and Lei's refinement for strong fairness), and the lasso through it.
  Pure; the semantics is TLA+'s, as writ.spec.liveness gives it.")

;; --- actions ----------------------------------------------------------------------------------

(defn takes?
  "Is a step labelled l one of action a's?  An event's label carries the values its
  parameters were drawn with, which an action with :with must match."
  [a [k s ev with :as l]]
  (cond (:or a) (boolean (some #(takes? % l) (:or a)))
        (:step a) (and (= :step k) (= (:step a) s))
        (and (:with a) (not= (:with a) with)) false
        (:at a) (and (= :event k) (= (:at a) s) (= (:event a) ev))
        :else (and (= :event k) (= (:event a) ev))))

(defn enabled?
  "Is ⟨a⟩_v enabled at node n of g: a step of a from n to another state?  Where g keeps
  the moves of each state before a restriction (:enabled-succ, writ.spec.action/restrict),
  any of them enables it."
  [g a n]
  (boolean (some (fn [{:keys [to label]}] (and (not= to n) (takes? a label)))
                 (get-in g [(if (:enabled-succ g) :enabled-succ :succ) n]))))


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

(declare fair-part*)

(defn fair-part
  "The fair part of component c of g under fairness fs: {:nodes [..] :edges [[u edge] ..]},
  the states a fair loop may visit and a step of each fairness its taking satisfies, or
  nil.  A weak fairness enabled throughout and never taken leaves none; a strong one
  enabled somewhere and never taken leaves the component without the states it is enabled
  at, searched again.  musts are predicates of a state each of which some state the loop
  visits must meet (a property's infinitely-often premises): a component with none for one
  leaves none."
  ([g fs c] (fair-part g fs c nil))
  ([g fs c musts]
   (when (every? #(some % c) musts)
     (fair-part* g fs c musts))))

(defn- fair-part*
  [g fs c musts]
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
              (some (fn [[_ c']] (fair-part g fs c' musts)) (sccs rest-nodes succs keep))))))

;; --- the lasso ------------------------------------------------------------------------------

(defn- path-to
  "The edges from the start to node m, by parent (node -> [prev edge])."
  [parent m]
  (loop [m m acc ()]
    (if-let [[prev ed] (get parent m)] (recur prev (cons ed acc)) (vec acc))))

(defn path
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

(defn loop-edges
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

(defn positions-of [edges] (vec (mapcat :ps edges)))

(defn lasso
  "The lasso of a violation: stem edges to c0, then the loop's edges back to it, as
  {:positions [..] :loop i}, i the index of c0's state."
  [g stem loop-eds]
  (let [pre (into (:start-ps g) (positions-of stem))
        lp (positions-of loop-eds)]
    {:positions (into pre (butlast lp)) :loop (dec (count pre))}))

(defn once-then-path
  "The edges of a shortest path in g from its first state to a state where q fails, at or
  after one where p holds (a violation of □(p → □q)), or nil."
  [g p q]
  (let [start [(:init g) (boolean (p (:init g)))]
        bad? (fn [[n seen]] (and seen (not (q n))))]
    (if (bad? start)
      []
      (loop [queue (conj clojure.lang.PersistentQueue/EMPTY start) parent {start nil}]
        (when-let [[n seen :as k] (peek queue)]
          (let [nexts (for [ed (get-in g [:succ n])
                            :let [k' [(:to ed) (or seen (boolean (p (:to ed))))]]
                            :when (not (contains? parent k'))]
                        [k' ed])
                parent (reduce (fn [m [k' ed]] (if (contains? m k') m (assoc m k' [k ed]))) parent nexts)]
            (if-let [[hit] (first (filter (comp bad? first) nexts))]
              (path-to parent hit)
              (recur (into (pop queue) (distinct (map first nexts))) parent))))))))
