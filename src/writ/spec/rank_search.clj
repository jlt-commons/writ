(ns writ.spec.rank-search
  "A rank for a temporal property that has none, found over the states its behaviours reach
  (writ.spec.liveness/state-graph), for the ranking proof to prove (writ.spec.liveness-rank,
  Quint's rules by way of writ.lean.temporal): untrusted, as proof search is.  writ-c7d.5
  proved properties by the rank a spec gives; this is the rank writ finds.

  The property's parts are the ranking proof's: R the region (:within, else P for leads-to,
  ¬q for eventually, everything for infinitely-often), Q the goal, A the fair action that
  makes progress (writ.spec.liveness-rank/helpful).  The candidates, in turn:

    distance    per state of R ∧ ¬Q the search reached, the fewest steps of A to Q (then the
                fewest steps of any action), a rank the explored graph gives
    fitted      per position, that distance as a constant, or as c - f or f + c of one
                measure f of the state: the value when it is a number, a number field of
                it or of the vars, the count of a collection field: a rank over every value
                of the position's type, which the obligations range over, not just the
                values the search reached
    table       else a lookup of the distance by the value, or by one field of it, 0 for
                the values the search did not reach: the obligations decide those
    zero        under SF1, rank 0: only A's steps reach the goal

  A candidate is kept when it is a natural number at each state of R ∧ ¬Q reached, no
  transition from one raises it while it stays in R short of Q, each step of A lowers it,
  and A is enabled there; the first kept is the property's :rank, as a map of positions to
  predicates, `{step (fn [s] ..)}`, which the check then proves.  The distance as a table
  of whole states is never put forward: a value with more entries than the search's would
  read 0.  A property that assumes several fairness and names none with :via is tried
  with each as A; the rank found names it as :via.

  As the ranking proof does: states at a first wait step A does not leave (one no
  transition enters) need no rank, as the run gets past them under the fairness that
  leaves them (writ-c7d.58); and where A is strongly fair but not enabled at every state,
  SF1 (writ-c7d.25) needs a lead rank too, the distance by another fair action's steps
  to a state where A moves, found as above and named :enable-rank and :enable-via."
  (:require [clojure.string :as str]))

;; --- the inputs --------------------------------------------------------------------------------

(defn- refinement [e t] (some #(when (= t (:name %)) %) (:refines e)))

(defn- base-type [e t]
  (loop [t t n 0]
    (if-let [r (and (symbol? t) (< n 20) (refinement e t))] (recur (:base r) (inc n)) t)))

(defn- default-value
  "A value of type t, the plainest: 0, false, empty, the first alternative."
  [e t]
  (let [t (base-type e t)]
    (cond
      (map? t) (into {} (for [[k ft] t
                              :when (not (and (seq? ft) (= 'Opt (first ft))))]
                          [k (default-value e ft)]))
      (contains? '#{Int Nat Long Integer} t) 0
      (= 'Bool t) false
      (or (keyword? t) (number? t) (string? t) (boolean? t)) t
      (seq? t) (case (first t)
                 Or (default-value e (second t))
                 Closed (default-value e (second t))
                 Set #{}
                 Vec []
                 Tuple (mapv #(default-value e %) (rest t))
                 Opt nil
                 nil)
      :else nil)))

(defn- inputs
  "The inputs the searches start from: every value of :in when it is finite (at most 20),
  else its plainest."
  [spec-ns e]
  (let [t ((requiring-resolve 'writ.spec.behaviour-route/entry-type) e)
        xs ((requiring-resolve 'writ.spec.model-search/finite-values) spec-ns e t)]
    (if (seq xs) (vec (take 20 xs)) [(default-value e t)])))

;; --- the graph ------------------------------------------------------------------------------------

(defn- lv-forms [f] (requiring-resolve (symbol "writ.spec.liveness-forms" (name f))))
(defn- lv [f] (requiring-resolve (symbol "writ.spec.liveness" (name f))))
(defn- act [f] (requiring-resolve (symbol "writ.spec.action" (name f))))

(defn- position [n] (if ((lv 'end-node?) n) (nth n 1) (first n)))

(defn- graphs
  "The state graphs from each input, merged: {:order [node ..] :succ {node [{:to :label}]}}."
  [spec-ns e]
  (let [depth ((requiring-resolve 'writ.spec.behaviour/depth-of) e {})
        gs (for [x (inputs spec-ns e)]
             (try ((lv 'state-graph) spec-ns x depth {}) (catch Throwable _ nil)))]
    {:order (vec (distinct (mapcat :order gs)))
     :succ (apply merge (map :succ gs))}))

(defn- distances
  "node -> the fewest steps along edges ok? from it to a node of goal, over g."
  [g goal ok?]
  (let [preds (reduce (fn [m [n es]] (reduce (fn [m {:keys [to label]}]
                                               (if (and (ok? label) (not= to n)) (update m to (fnil conj []) n) m))
                                             m es))
                      {} (:succ g))
        start (filter goal (:order g))]
    (loop [q (into clojure.lang.PersistentQueue/EMPTY start) d (zipmap start (repeat 0))]
      (if-let [n (peek q)]
        (let [ns (remove #(contains? d %) (get preds n))]
          (recur (into (pop q) ns) (into d (for [m ns] [m (inc (get d n))]))))
        d))))

;; --- measures ------------------------------------------------------------------------------------

(defn- measures
  "[form f] of the numbers a state at a position may be measured by, f a fn of a node: the
  value when a number, a number field of it or of the vars, the count of a collection one."
  [nodes]
  (let [n0 (first nodes)
        v ((act 'value-of) n0)
        vs ((act 'vars-of) n0)
        of (fn [src sym m]
             (for [[k x] (sort-by (comp str key) (if (map? m) m {}))
                   :when (keyword? k)
                   m [(when (number? x) [(list k sym) #(get (src %) k)])
                      (when (coll? x) [(list 'count (list k sym)) #(count (get (src %) k))])]
                   :when m]
               m))]
    (vec (concat (when (number? v) [['s (act 'value-of)]])
                 (of (act 'value-of) 's v)
                 (of (act 'vars-of) 'v vs)))))

(defn- fit
  "A form of s and v that is d at each node of ns (d a fn of a node), or nil: a constant, or
  c - f or f + c of a measure f."
  [ns d]
  (let [ds (map d ns)]
    (cond
      (empty? ns) 0
      (apply = ds) (first ds)
      :else (some (fn [[form f]]
                    (let [fs (map f ns)]
                      (when (every? integer? fs)
                        (let [down (map + ds fs) up (map - ds fs)]
                          (cond (apply = down) (list '- (first down) form)
                                (apply = up) (if (zero? (first up)) form (list '+ form (first up))))))))
                  (measures ns)))))

(defn- table
  "A form of s that is d at each node of ns (the nodes at a position short of the goal),
  as a lookup, 0 elsewhere: of the value when it is no map, else of one of its fields
  (its value at a node fixes d there), keyed by a field so that a value with more
  entries than the search's reads the same; nil when none does."
  [ns d]
  (let [vs (map (act 'value-of) ns)
        keyed (fn [kf form]
                (let [by (group-by kf ns)]
                  (when (and (every? (fn [[k g]] (and (not (coll? k)) (apply = (map d g)))) by)
                             (every? integer? (map d ns)))
                    (list 'get (list 'quote (into (sorted-map-by #(compare (pr-str %1) (pr-str %2)))
                                                  (for [[k g] by] [k (d (first g))])))
                          form 0))))]
    (when (seq ns)
      (if (some map? vs)
        (when (every? map? vs)
          (some (fn [k] (when (every? #(contains? % k) vs) (keyed #(get ((act 'value-of) %) k) (list k 's))))
                (sort-by str (filter keyword? (keys (first vs))))))
        (keyed (act 'value-of) 's)))))

(defn- rank-fn [body]
  (let [vars? (boolean (some #{'v} (tree-seq coll? seq body)))
        s? (boolean (some #{'s} (tree-seq coll? seq body)))]
    (list 'fn (if vars? [(if s? 's '_) 'v] [(if s? 's '_)]) body)))

;; --- the check of a candidate --------------------------------------------------------------------

(defn- rank-of
  "The value of rank r (a map of positions to fn forms) at node n."
  [spec-ns r n]
  (if-let [f (get r (position n))]
    (try (let [g ((requiring-resolve 'writ.spec.behaviour-run/pred-fn) (symbol spec-ns) f)]
           (if (= 2 (count (second f))) (g ((act 'value-of) n) ((act 'vars-of) n)) (g ((act 'value-of) n))))
         (catch Throwable _ ::none))
    0))

(defn- nat? [k] (and (integer? k) (<= 0 k)))

(defn- move-problem
  "Why move {:to :label} from node n, ranked k, breaks rank m, or nil."
  [{:keys [in? goal? fair?]} m n k {:keys [to label]}]
  (when (and (in? to) (not (goal? to)) (not= to n))
    (let [k' (m to)]
      (cond (not (nat? k')) (str "the rank at " (pr-str to) " is " (pr-str k'))
            (and (fair? label) (not (< k' k))) (str "a fair step from " (pr-str n) " does not lower it")
            (> k' k) (str "a step from " (pr-str n) " raises it")))))

(defn- moves? [g fair? n] (some #(and (fair? (:label %)) (not= n (:to %))) (get (:succ g) n)))

(defn- node-problem
  "Why node n of g breaks rank m, or nil.  A node at an entry position (skip?) needs none;
  under SF1 (lead?) the fair action need not move from every node, the lead rank's
  check sees to its enabling."
  [g {:keys [in? goal? fair? skip? lead?] :as ctx} m n]
  (when (and (in? n) (not (goal? n)) (not ((or skip? (constantly false)) n)))
    (let [k (m n)
          es (get (:succ g) n)]
      (cond
        (not (nat? k)) (str "the rank at " (pr-str n) " is " (pr-str k) ", no natural number")
        (and (not lead?) (not (moves? g fair? n))) (str "no fair step moves from " (pr-str n))
        :else (some #(move-problem ctx m n k %) es)))))

(defn- lead-move-problem
  "Why move {:to :label} from open node n, lead rank k, breaks lead rank lv, or nil."
  [{:keys [open?]} w? lv n k {:keys [to label]}]
  (when (and (open? to) (not= to n))
    (let [k' (lv to)]
      (cond (not (nat? k')) (str "the lead rank at " (pr-str to) " is " (pr-str k'))
            (and (w? label) (not (< k' k))) (str "a lead step from " (pr-str n) " does not lower it")
            (> k' k) (str "a step from " (pr-str n) " raises the lead rank")))))

(defn- lead-node-problem
  "Why open node n of g breaks lead rank lv, or nil."
  [g {:keys [fair?] :as ctx} w? lv n]
  (let [k (lv n)]
    (cond
      (not (nat? k)) (str "the lead rank at " (pr-str n) " is " (pr-str k))
      (zero? k) (when-not (moves? g fair? n) (str "the fair action does not move from " (pr-str n) ", where the lead rank is 0"))
      (not (moves? g w? n)) (str "no lead step moves from " (pr-str n))
      :else (some #(lead-move-problem ctx w? lv n k %) (get (:succ g) n)))))

(defn- lead-problem
  "Why lead rank l (SF1's second, a map of positions to fn forms) does not bring the fair
  action's enabling around over g, the lead action w?, or nil: at each node of R ∧ ¬Q past
  the entry, l is a natural number; where it is 0 the fair action moves; elsewhere a step
  of w moves, no step into R ∧ ¬Q raises l and one of w lowers it."
  [spec-ns g {:keys [open?] :as ctx} w? l]
  (let [lv #(rank-of spec-ns l %)]
    (some #(when (open? %) (lead-node-problem g ctx w? lv %)) (:order g))))

(defn- problem
  "Why rank r does not prove the property over g (its region in?, goal goal? and fair action
  fair? given), or nil."
  [spec-ns g ctx r]
  (let [m #(rank-of spec-ns r %)]
    (or (:entry-problem ctx) (some #(node-problem g ctx m %) (:order g)))))

;; --- the search ----------------------------------------------------------------------------------

(def kinds #{:eventually :leads-to :infinitely-often})

(defn- helpfuls
  "The fair actions a rank of p may lower with: :via's, the one fairness p assumes, else each
  of them in turn (a rank found with one names it as :via); or {:why ..}."
  [e p]
  (let [fs ((lv 'fairness) e p)]
    (if (or (:via p) (<= (count fs) 1))
      (let [A ((requiring-resolve 'writ.spec.liveness-rank/helpful) e p)] (if (:why A) A [A]))
      (vec (for [f fs] (assoc f :via (:form f)))))))

(defn- region-of
  "in?, a node's state in p's region (:within, else P or ¬Q) and its :invariant ones."
  [spec-ns e p g holds?]
  (let [f (:formula p)
        region (or (:within p) (case (:kind f) :leads-to (:p f) :eventually {:not (:q f)} nil))
        invs (keep (fn [nm] (some #(when (= nm (:name %)) %) (:behaviour-invariants e))) (:invariants p))
        meets? (requiring-resolve 'writ.spec.behaviour-induction/meets?)
        in-invs? (fn [n] (every? (fn [inv] (meets? spec-ns inv (position n) ((act 'value-of) n)
                                                   (into {} (for [[k x] ((act 'vars-of) n)] [(symbol (name k)) x]))))
                                 invs))]
    (fn [n] (and (in-invs? n) (or (nil? region) (holds? region n))))))

(defn- search-ctx
  "What the search for a rank of p over g with fair action A reads: the region, the goal,
  the entry positions it skips (writ-c7d.58, as the proof's entry route has them), the
  open nodes (in the region, short of the goal, past the entry), and whether SF1 is
  needed (A strong and not moving from every open node)."
  [spec-ns e p g A]
  (let [f (:formula p)
        holds? (fn [pr n] ((lv 'holds?) spec-ns g pr n))
        goal? #(holds? (:q f) %)
        in? (region-of spec-ns e p g holds?)
        fair? #((lv 'takes?) (:action A) %)
        ps ((requiring-resolve 'writ.spec.liveness-rank/positions) e)
        ts ((requiring-resolve 'writ.spec.behaviour-induction/transitions)
            (assoc ((requiring-resolve 'writ.spec.behaviour/law-ctx) e) :spec-ns spec-ns))
        route ((requiring-resolve 'writ.spec.liveness-rank/entry-route) e p A ps ts)
        entry (if (:why route) #{} (set (:entry route)))
        skip? #(contains? entry (position %))
        open (filter #(and (in? %) (not (goal? %)) (not (skip? %))) (:order g))]
    {:in? in? :goal? goal? :fair? fair? :skip? skip? :ps ps :route route :open open :open? (set open)
     :lead? (and (= :strong (:kind A)) (some #(not (moves? g fair? %)) open))
     :entry-problem (when (and (= :leads-to (:kind f)) (seq entry))
                      (some #(when (and (skip? %) (holds? (:p f) %) (not (goal? %)))
                               (str "P holds short of Q at " (pr-str %) ", which no transition enters"))
                            (:order g)))}))

(defn- fitted-rank
  "A rank that is distance d at each open node of ctx, fitted per position, or nil."
  [{:keys [ps open]} d]
  (when (every? #(contains? d %) open)
    (let [by-pos (group-by position open)
          forms (into {} (for [pos ps] [pos (or (fit (get by-pos pos) d) (table (get by-pos pos) d))]))]
      (when (every? some? (vals forms))
        (into (sorted-map-by #(compare (str %1) (str %2)))
              (for [[pos body] forms] [pos (rank-fn body)]))))))

(defn- lead-candidates
  "SF1's lead ranks: per lead action W (:enable-via's, else a fairness other than A and the
  entry's), the distance by W's steps to an open node A moves from, fitted: [W w? l]."
  [e p g A {:keys [route open? fair?] :as ctx}]
  (let [fs ((lv 'fairness) e p)
        Ws (if (:enable-via p)
             (filter #(= (:enable-via p) (:action %)) fs)
             (remove #(contains? #{(:action A) (get-in route [:F0 :action])} (:action %)) fs))]
    (for [W Ws
          :let [w? #((lv 'takes?) (:action W) %)
                l (fitted-rank ctx (distances g #(and (open? %) (moves? g fair? %)) w?))]
          :when l]
      [W w? l])))

(defn- first-passing
  "The first of xs that (problem x) finds nothing wrong with, each problem found kept in tried."
  [tried problem xs]
  (first (filter (fn [x] (let [why (problem x)]
                           (when why (swap! tried conj why))
                           (nil? why)))
                 xs)))

(defn- with-action
  "A rank for property p over graph g, its fair action A: {:rank r}, with :enable-rank and
  :enable-via under SF1, or {:tried [why ..]}."
  [spec-ns e p g A]
  (let [{:keys [goal? fair? ps open lead?] :as ctx} (search-ctx spec-ns e p g A)
        dists [(distances g goal? fair?) (distances g goal? (constantly true))]
        cands (distinct (concat (keep #(fitted-rank ctx %) dists)
                                ;; rank 0: only the fair action's steps reach the goal, as SF1 often has it
                                (when lead? [(into (sorted-map-by #(compare (str %1) (str %2))) (zipmap ps (repeat '(fn [_] 0))))])))
        tried (atom [])
        leads (when lead? (lead-candidates e p g A ctx))
        lead-ok (when lead? (first-passing tried (fn [[_ w? l]] (lead-problem spec-ns g ctx w? l)) leads))
        r (when (or (not lead?) lead-ok) (first-passing tried #(problem spec-ns g ctx %) cands))]
    (when (and lead? (empty? leads))
      (swap! tried conj (str (pr-str (:form A)) " is strongly fair but not enabled at every state short of the goal,"
                             " and no other fair action's steps fit a lead rank to where it is")))
    (if r
      (cond-> {:rank r}
        lead-ok (assoc :enable-rank (nth lead-ok 2) :enable-via (:form (first lead-ok))))
      {:tried (if (seq @tried)
                @tried
                [(if (seq (remove #(every? (fn [d] (contains? d %)) dists) open))
                   (str "from some state the search reached, no step of " (pr-str (:form A)) " leads to the goal")
                   "no measure of the state fits the distance to the goal")])})))

(defn find-rank
  "A rank for property p of spec-ns's spec e: {:rank {position (fn ..)} :states n}, with
  :via when p assumes several fairness and names none, or {:none why}."
  [spec-ns e p]
  (let [f (:formula p)
        As (helpfuls e p)]
    (cond
      (not (contains? kinds (:kind f))) {:none (str "a " (name (:kind f)) " property is not proved by a rank of states")}
      (:why As) {:none (:why As)}
      :else
      (let [g (graphs spec-ns e)
            rs (for [A As] [A (with-action spec-ns e p g A)])]
        (if-let [[A r] (first (filter (comp :rank second) rs))]
          (cond-> {:rank (:rank r) :states (count (:order g))}
            (and (:via A) (not (:via p))) (assoc :via (:via A))
            (:enable-rank r) (assoc :enable-rank (:enable-rank r))
            (and (:enable-via r) (not (:enable-via p))) (assoc :enable-via (:enable-via r)))
          {:none (str "no candidate rank holds over the " (count (:order g)) " states searched: "
                      (str/join "; " (distinct (mapcat (comp #(take 1 %) :tried second) rs))))})))))

(defn with-ranks
  "Spec e with a rank found for each of its temporal properties that has none (as a
  `:synthesized` note on each, found or not)."
  [e spec-ns _opts]
  (update e :behaviour-temporals
          (fn [ps] (mapv (fn [p]
                           (if (or (contains? p :rank) (not (contains? kinds (get-in p [:formula :kind]))))
                             p
                             (let [r (try (find-rank spec-ns e p)
                                          (catch Throwable t {:none (str "the search failed: " (ex-message t))}))]
                               (cond-> (assoc p :synthesized r)
                                 (:rank r) (assoc :rank (:rank r))
                                 (:via r) (assoc :via ((lv-forms 'parse-action) (:via r)))
                                 (:enable-rank r) (assoc :enable-rank (:enable-rank r))
                                 (:enable-via r) (assoc :enable-via ((lv-forms 'parse-action) (:enable-via r)))))))
                         ps))))
