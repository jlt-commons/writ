(ns writ.spec.behaviour-run
  "Running a behaviour spec's graph through the real fns: a step's
  outcome and value read off its result, the walk of a run from an input
  of at most :depth steps, and the fns walked laws call (visits-tagged?,
  visits-meet?, takes?, pattern-holds?).  A run cut off at :depth makes
  its law inconclusive."
  (:require [clojure.string :as str]
            [writ.spec.behaviour-graph :as bgraph :refer [nested? pattern-names predicates spec-of tagged-as]]
            [writ.spec.static :refer [refines-of]]
            [writ.spec.surface :refer [registry]]
            [writ.spec.temporal :as temporal]
            [writ.spec.vars :as vars]
            [writ.trace :as trace]))

(defn outcome-of
  "The outcome among outcomes that result r is tagged with: the head of a
  vector, the outcome itself or the constructor named for it.  nil when r
  is tagged with none of them."
  [outcomes r]
  (when (and (vector? r) (keyword? (first r)))
    (tagged-as outcomes (first r))))

(defn value-of
  "The value a tagged result r passes along its edge: what follows the tag,
  nil for nothing, the item for one, a vector of them for more."
  [r]
  (case (count r) 1 nil 2 (second r) (subvec r 1)))

(def default-depth
  "The steps a walked run may take before it is cut off, unless the spec
  or the check gives :depth."
  10000)

(defn- step-fn
  "The fn of step of target, read through its var at each call, so a
  stand-in put in its place is the one run.  A step a `step` form maps to
  fns fs runs them in turn, each given the one before's result."
  ([target step] (step-fn target step nil))
  ([target step fs]
   (require target)
   (let [vs (mapv #(find-var (if (namespace %) % (symbol (str target) (str %)))) (or fs [step]))]
     (fn [x] (reduce (fn [acc v] ((deref v) acc)) x vs)))))

(def ^:private compiled
  "[spec-ns pred] -> the predicate as a fn, made once."
  (atom {}))

(defn pred-fn
  "Predicate p of spec-ns, a fn form or a spec fn's name, as a fn."
  [spec-ns p]
  (or (get @compiled [spec-ns p])
      (let [f (binding [*ns* (the-ns spec-ns)]
                (if (symbol? p) (deref (ns-resolve spec-ns p)) (eval p)))]
        (swap! compiled assoc [spec-ns p] f)
        f)))

(defn machine-of
  "The machine of spec entry e, of spec-ns, as {:entry step :vars [var]
  :steps {step {:edges {outcome target} :run f :preds {outcome f}}}}, a
  nested step's :run its spec's machine.  seen guards a spec that
  contains itself."
  [spec-ns e seen]
  (let [preds (predicates e (refines-of e))
        passes (into {} (:behaviour-passes e))]
    {:entry (ffirst (:behaviour-graph e))
     :combine (fn [j os] (bgraph/combined e j os))
     ;; the references of the spec's `vars`, whose values a run records per step
     :vars (vars/refs-of e)
     :steps (into {} (for [[step edges] (:behaviour-graph e)]
                       [step (cond-> {:edges edges
                                      :run (cond
                                             (bgraph/join-step? step) nil
                                             (nested? step)
                                             (when-let [[ins ie] (when-not (contains? seen step) (spec-of step))]
                                               (machine-of ins ie (conj seen (:target e))))
                                             :else (step-fn (:target e) step (get (bgraph/step-maps e) step)))}
                               (bgraph/join-step? step)
                               (merge (select-keys (get-in e [:behaviour-joins step]) [:members :combine]))
                               (contains? preds step)
                               (assoc :preds (into {} (for [[o p] (get preds step)] [o (pred-fn spec-ns p)])))
                               ;; what `passes` makes of the value an edge passes on
                               (seq (get passes step))
                               (assoc :passes (into {} (for [[o f] (get passes step)] [o (pred-fn spec-ns f)]))))]))}))

(defn passed
  "What step st of a machine passes on along its edge for outcome o, v
  its value: what `passes` makes of it, else v."
  [st o v]
  (if-let [f (get (:passes st) o)] (f v) v))

(declare take-step)

(def ^:private max-runs
  "The most runs a walk from one input fans out to, one per choice of
  the first to finish among the steps an `any` starts."
  64)

(defn- run-step
  "Run state w (a walk so far) after step s, of machine steps, runs on
  x: [w' o v], o nil when its result is in none of its outcomes, or [w'
  :cut-off] when a nested spec's run was cut off.  The step is entered
  in w's :trace unless entered? says it already was."
  [steps w s x depth entered?]
  (let [st (get steps s)
        r (take-step st x depth)
        w (cond-> w (not entered?) (update :trace conj {:kind :step :step s :v x}))]
    (if (map? r)
      [(-> w (update :seen conj [s x nil]) (assoc :cut-off (:cut-off r))) :cut-off]
      (let [[o v res] r]
        [(cond-> (-> w
                     (update :visits conj [s o])
                     (update :seen conj [s x (if (map? (:run st)) r res)])
                     (update :passed conj v))
           o (update :trace conj {:kind :outcome :step s :outcome o :v v}))
         o v]))))

(defn- branch
  "The run of the branch that starts at step b on x, one step at a time,
  to the step of a join it reaches: {:w :member :o :v}, or {:w} when it
  stopped first (cut off, or a result in none of a step's outcomes)."
  [{:keys [steps]} b x depth n]
  (loop [s b, x x, w {:visits [] :seen [] :passed [] :trace []}]
    (let [[w o v] (run-step steps w s x depth false)
          nxt (when (and o (not= :cut-off o)) (get-in steps [s :edges o]))]
      (cond (= :cut-off o) {:w w}
            (nil? nxt) {:w w}
            (bgraph/join-step? nxt) {:w w :member s :o o :v v :join nxt}
            (not (symbol? nxt)) {:w w}
            (< (+ n (count (:visits w))) depth) (recur nxt v w)
            :else {:w (assoc w :cut-off nxt)}))))

(defn- joined
  "The run state w with the branches bs, run at once from one value, as
  run: their steps in the order the branches are named, and the join's
  outcome from theirs, :par in the trace for the orders they may run
  in.  [w' join o v], o nil when a branch stopped."
  [{:keys [combine steps]} w bs]
  (let [w' (-> w
               (update :visits into (mapcat (comp :visits :w) bs))
               (update :seen into (mapcat (comp :seen :w) bs))
               (update :passed into (mapcat (comp :passed :w) bs))
               (update :trace conj {:par (mapv (comp :trace :w) bs)}))
        cut (some (comp :cut-off :w) bs)]
    (cond
      cut [(assoc w' :cut-off cut) nil nil nil]
      (some #(nil? (:member %)) bs) [w' nil nil nil]
      :else
      (let [j (:join (first bs))
            members (:members (get steps j))
            by (into {} (map (juxt :member identity) bs))
            os (mapv #(:o (get by %)) members)
            vs (mapv #(:v (get by %)) members)
            o (combine j os)
            v (cond (nil? o) nil
                    (:combine (get steps j)) vs
                    (= :ok o) vs
                    :else (:v (get by (nth members (first (keep-indexed (fn [i x] (when (not= :ok x) i)) os))))))]
        [(cond-> (-> w' (update :visits conj [j o]) (update :seen conj [j vs nil]) (update :passed conj v))
           o (update :trace conj {:kind :outcome :step j :outcome o :v v}))
         j o v]))))

(defn walks
  "The runs of machine m from x, each of at most depth steps: one, or
  one per choice of the first to finish where an `any` starts steps at
  once (at most max-runs).  A run is {:visits [[step outcome] ...]
  :seen [[step input result] ...] :passed [value ...] :end [outcome
  value] :trace [position ...]}, :end nil when a step's result is in
  none of its outcomes, and :cut-off, the step the run was at, when it
  took depth steps and reached no outcome of the spec.  Steps `all`
  starts run one branch after another, on the value its edge passes on,
  each to the step of the join it reaches; :trace keeps them apart,
  {:par [trace ...]}, so a pattern can be read on every order they may
  run in (interleavings)."
  ([m x] (walks m x default-depth))
  ([{:keys [entry steps] :as m} x depth]
   (letfn [(go [s x w entered?]
             (let [[w o v] (run-step steps w s x depth entered?)]
               (if (= :cut-off o)
                 [w]
                 (follow s o v w))))
           (follow [s o v w]
             (let [nxt (when o (get-in steps [s :edges o]))]
               (cond
                 (keyword? nxt) [(-> w (assoc :end [nxt v]) (update :trace conj {:kind :end :out nxt :v v}))]
                 (nil? nxt) [w]
                 (>= (count (:visits w)) depth) [(assoc w :cut-off (if (seq? nxt) (second nxt) nxt))]
                 (and (seq? nxt) (= 'all (first nxt)))
                 (let [bs (mapv #(branch m % v depth (count (:visits w))) (rest nxt))
                       [w j o' v'] (joined m w bs)]
                   (if (and o' (not (:cut-off w))) (follow j o' v' w) [w]))
                 (and (seq? nxt) (= 'any (first nxt)))
                 (let [w (update w :trace conj {:par (mapv (fn [b] [{:kind :step :step b :v v}]) (rest nxt))})]
                   (mapcat #(go % v w true) (rest nxt)))
                 :else (go nxt v w false))))]
     (vec (take max-runs (go entry x {:visits [] :seen [] :passed [] :trace []} false))))))

(defn walk
  "A run of machine m from x of at most depth steps (walks): the first,
  where an `any` gives several."
  ([m x] (walk m x default-depth))
  ([m x depth] (first (walks m x depth))))

(defn- by-preds
  "[outcome r r] of result r, the one outcome whose predicate holds; nil
  when none or several do."
  [preds r]
  (let [os (for [[o p] preds :when (try (p r) (catch Throwable _ false))] o)]
    (when (= 1 (count os)) [(first os) r r])))

(defn- take-step
  "[outcome value result] of step st run on x, [nil nil result] when its
  result is in none of its outcomes, or {:cut-off step} when a nested
  spec's run was cut off.  A nested spec's result is its [outcome value]."
  [{:keys [run edges preds] :as st} x depth]
  (cond (map? run) (let [w (walk run x depth)] (if (:cut-off w) (select-keys w [:cut-off]) (:end w)))
        preds (let [[o v r] (by-preds preds (run x))] (if o [o (passed st o v) r] [nil nil nil]))
        run (let [r (run x)]
              (if-let [o (outcome-of (keys edges) r)] [o (passed st o (value-of r)) r] [nil nil r]))))

(def ^:dynamic *cut-offs*
  "While a law runs, an atom the walk adds each run it cut off to."
  nil)

(def cut-off-note
  "What a cut-off run's message says, by which it is told apart."
  "without reaching an outcome in :out")

(defn- cut-off-message [x depth step]
  (str "the run from " (pr-str x) " took " depth " steps " cut-off-note ", at step `" step
       "` (raise :depth or check for a loop)"))

(defn- visits
  "The walks of spec-ns's graph from x, step s run as f, cut off at
  depth (walks)."
  [spec-ns s f x depth]
  (let [s (symbol s)
        m (cond-> (machine-of (symbol spec-ns) (get @registry (symbol spec-ns)) #{})
            f (assoc-in [:steps s :run] f))
        ws (walks m x depth)]
    (doseq [w ws]
      (when-let [c (:cut-off w)]
        (when *cut-offs* (swap! *cut-offs* conj (cut-off-message x depth c)))))
    ws))

(defn visits-tagged?
  "In a law: does every visit of step s, run as f, on the run of spec-ns's
  graph from x give one of its outcomes?  A run cut off before it ends
  says neither: it throws, and the law is inconclusive."
  ([spec-ns s f x] (visits-tagged? spec-ns s f x default-depth))
  ([spec-ns s f x depth]
   (let [s (symbol s)
         ws (visits spec-ns s f x depth)
         ok? (every? (fn [w] (every? (fn [[s' o]] (or (not= s s') (some? o))) (:visits w))) ws)]
     (if-let [w (and ok? (first (filter :cut-off ws)))]
       (throw (ex-info (cut-off-message x depth (:cut-off w)) {:writ/cut-off true}))
       ok?))))

(defn visits-meet?
  "In a law: does every visit of step s, run as f (or as it is, for nil),
  on the run of spec-ns's graph from x meet check, a fn of the step's
  input and its result?  A run cut off before it ends throws, as for
  visits-tagged?."
  [spec-ns s f x depth check]
  (let [s (symbol s)
        ws (visits spec-ns s f x depth)
        ok? (every? (fn [w] (every? (fn [[s' in r]] (or (not= s s') (check in r))) (:seen w))) ws)]
    (if-let [w (and ok? (first (filter :cut-off ws)))]
      (throw (ex-info (cut-off-message x depth (:cut-off w)) {:writ/cut-off true}))
      ok?)))

(defn takes?
  "In a law: does the run of spec-ns's graph from x, step s run as f, take
  s's outcome o?"
  ([spec-ns s f o x] (takes? spec-ns s f o x default-depth))
  ([spec-ns s f o x depth]
   (boolean (some (fn [w] (some #(= [(symbol s) o] %) (:visits w))) (visits spec-ns s f x depth)))))

(defn inconclusive
  "Law result r, inconclusive when a run it rests on was cut off: a
  universal law that failed on one, or an existential one whose witness
  was not found while runs were (cut-offs, the messages)."
  [r cut-offs]
  (let [thrown (some (fn [[_ v]] (when (and (string? v) (str/includes? v cut-off-note))
                                   (str/replace-first v #"^threw: " "")))
                     (:detail r))]
    (cond
      (not= :failed (:status r)) r
      thrown (-> r (assoc :status :inconclusive :why thrown) (dissoc :counterexample :detail :original))
      (seq cut-offs) (-> r (assoc :status :inconclusive
                                  :why (str "no run that finished took it, and " (first cut-offs)))
                         (dissoc :counterexample :detail))
      :else r)))

(defn- walks-from
  "The walks of spec-ns's graph from x, cut off at depth, each step named
  in fs, by name, run as its fn there."
  ([spec-ns x depth] (walks-from spec-ns x depth {}))
  ([spec-ns x depth fs]
   (walks (reduce (fn [m [s f]] (assoc-in m [:steps (symbol s) :run] f))
                  (machine-of (symbol spec-ns) (get @registry (symbol spec-ns)) #{})
                  fs)
          x depth)))

(defn- walk-from
  "The first of walks-from."
  ([spec-ns x depth] (walk-from spec-ns x depth {}))
  ([spec-ns x depth fs] (first (walks-from spec-ns x depth fs))))

(defn run-trace
  "The run of spec-ns's graph from x, cut off at depth, as a writ.trace:
  each step entered with its value, its outcome, and the outcome of the
  spec it ends in.  For pattern nm, of a graph with steps at once, the
  order of a run that breaks it (meta :order true)."
  ([spec-ns x depth] (run-trace spec-ns x depth nil))
  ([spec-ns x depth nm]
   (let [ws (walks-from spec-ns x depth)
         p (when nm (some (fn [[n p]] (when (= nm n) p)) (pattern-names (get @registry (symbol spec-ns)))))
         pred #(try ((pred-fn (symbol spec-ns) %1) %2) (catch Throwable _ false))
         broken (when (and p (some #(some :par (:trace %)) ws))
                  (first (keep #(temporal/breaking-order p % pred) ws)))
         meta (cond-> {:spec (symbol spec-ns) :in x :depth depth} nm (assoc :pattern nm))]
     (if broken
       (trace/order broken (cond-> (assoc meta :order true) (:end (first ws)) (assoc :end (:end (first ws)))))
       (trace/of-walk (first ws) meta)))))

(defn pattern-holds?
  "In a law: does the run of spec-ns's graph from x, each step named in
  fs run as its fn there, meet its pattern nm?  A run cut off at depth
  that no continuation would decide throws, and the law is
  inconclusive; a run stopped by a result in none of its step's
  outcomes breaks that step's laws, not this one, unless it already
  broke the pattern (writ.spec.temporal/walk-verdict)."
  [spec-ns nm x depth fs]
  (let [ws (walks-from spec-ns x depth fs)
        p (some (fn [[n p]] (when (= nm n) p)) (pattern-names (get @registry (symbol spec-ns))))
        vs (map (fn [w] [w (temporal/walk-verdict p w #(try ((pred-fn (symbol spec-ns) %1) %2) (catch Throwable _ false)))])
                ws)]
    (if-let [[w] (and (not-any? #(= :violated (second %)) vs)
                      (first (filter #(and (= :inconclusive (second %)) (:cut-off (first %))) vs)))]
      (throw (ex-info (cut-off-message x depth (:cut-off w)) {:writ/cut-off true}))
      (not-any? #(= :violated (second %)) vs))))
