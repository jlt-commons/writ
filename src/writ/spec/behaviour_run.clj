(ns writ.spec.behaviour-run
  "Running a behaviour spec's graph through the real fns: a step's
  outcome and value read off its result, the walk of a run from an input
  of at most :depth steps, and the fns walked laws call (visits-tagged?,
  visits-meet?, takes?, pattern-holds?).  A run cut off at :depth makes
  its law inconclusive."
  (:require [clojure.string :as str]
            [writ.spec.behaviour-graph :refer [nested? pattern-names predicates spec-of tagged-as]]
            [writ.spec.static :refer [refines-of]]
            [writ.spec.surface :refer [registry]]
            [writ.spec.temporal :as temporal]))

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
  stand-in put in its place is the one run."
  [target step]
  (let [s (symbol (str target) (str step))
        v (do (require target) (find-var s))]
    (fn [x] ((deref v) x))))

(def ^:private compiled
  "[spec-ns pred] -> the predicate as a fn, made once."
  (atom {}))

(defn- pred-fn
  "Predicate p of spec-ns, a fn form or a spec fn's name, as a fn."
  [spec-ns p]
  (or (get @compiled [spec-ns p])
      (let [f (binding [*ns* (the-ns spec-ns)]
                (if (symbol? p) (deref (ns-resolve spec-ns p)) (eval p)))]
        (swap! compiled assoc [spec-ns p] f)
        f)))

(defn- machine-of
  "The machine of spec entry e, of spec-ns, as {:entry step :steps {step
  {:edges {outcome target} :run f :preds {outcome f}}}}, a nested step's
  :run its spec's machine.  seen guards a spec that contains itself."
  [spec-ns e seen]
  (let [preds (predicates e (refines-of e))]
    {:entry (ffirst (:behaviour-graph e))
     :steps (into {} (for [[step edges] (:behaviour-graph e)]
                       [step (cond-> {:edges edges
                                      :run (if (nested? step)
                                             (when-let [[ins ie] (when-not (contains? seen step) (spec-of step))]
                                               (machine-of ins ie (conj seen (:target e))))
                                             (step-fn (:target e) step))}
                               (contains? preds step)
                               (assoc :preds (into {} (for [[o p] (get preds step)] [o (pred-fn spec-ns p)]))))]))}))

(declare take-step)

(defn walk
  "A run of machine m from x of at most depth steps: {:visits [[step
  outcome] ...] :seen [[step input result] ...] :end [outcome value]},
  :end nil when a step's result is in none of its outcomes, and :cut-off,
  the step the run was at, when it took depth steps and reached no
  outcome of the spec."
  ([m x] (walk m x default-depth))
  ([{:keys [entry steps]} x depth]
   (loop [s entry, x x, visits [], seen [], passed []]
     (let [st (get steps s)
           r (take-step st x depth)]
       (if (map? r)
         {:visits visits :seen (conj seen [s x nil]) :passed passed :cut-off (:cut-off r)}
         (let [[o v res] r
               visits (conj visits [s o])
               seen (conj seen [s x (if (map? (:run st)) r res)])
               passed (conj passed v)
               nxt (when o (get (:edges st) o))]
           (cond (keyword? nxt) {:visits visits :seen seen :passed passed :end [nxt v]}
                 (nil? nxt) {:visits visits :seen seen :passed passed}
                 (< (count visits) depth) (recur nxt v visits seen passed)
                 :else {:visits visits :seen seen :passed passed :cut-off nxt})))))))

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
  [{:keys [run edges preds]} x depth]
  (cond (map? run) (let [w (walk run x depth)] (if (:cut-off w) (select-keys w [:cut-off]) (:end w)))
        preds (or (by-preds preds (run x)) [nil nil nil])
        run (let [r (run x)]
              (if-let [o (outcome-of (keys edges) r)] [o (value-of r) r] [nil nil r]))))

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
  "A walk of spec-ns's graph from x, step s run as f, cut off at depth."
  [spec-ns s f x depth]
  (let [s (symbol s)
        m (cond-> (machine-of (symbol spec-ns) (get @registry (symbol spec-ns)) #{})
            f (assoc-in [:steps s :run] f))
        w (walk m x depth)]
    (when-let [c (:cut-off w)]
      (when *cut-offs* (swap! *cut-offs* conj (cut-off-message x depth c))))
    w))

(defn visits-tagged?
  "In a law: does every visit of step s, run as f, on the run of spec-ns's
  graph from x give one of its outcomes?  A run cut off before it ends
  says neither: it throws, and the law is inconclusive."
  ([spec-ns s f x] (visits-tagged? spec-ns s f x default-depth))
  ([spec-ns s f x depth]
   (let [s (symbol s)
         w (visits spec-ns s f x depth)
         ok? (every? (fn [[s' o]] (or (not= s s') (some? o))) (:visits w))]
     (if (and ok? (:cut-off w))
       (throw (ex-info (cut-off-message x depth (:cut-off w)) {:writ/cut-off true}))
       ok?))))

(defn visits-meet?
  "In a law: does every visit of step s, run as f (or as it is, for nil),
  on the run of spec-ns's graph from x meet check, a fn of the step's
  input and its result?  A run cut off before it ends throws, as for
  visits-tagged?."
  [spec-ns s f x depth check]
  (let [s (symbol s)
        w (visits spec-ns s f x depth)
        ok? (every? (fn [[s' in r]] (or (not= s s') (check in r))) (:seen w))]
    (if (and ok? (:cut-off w))
      (throw (ex-info (cut-off-message x depth (:cut-off w)) {:writ/cut-off true}))
      ok?)))

(defn takes?
  "In a law: does the run of spec-ns's graph from x, step s run as f, take
  s's outcome o?"
  ([spec-ns s f o x] (takes? spec-ns s f o x default-depth))
  ([spec-ns s f o x depth]
   (boolean (some #(= [(symbol s) o] %) (:visits (visits spec-ns s f x depth))))))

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

(defn- walk-from
  "The walk of spec-ns's graph from x, cut off at depth, each step named
  in fs, by name, run as its fn there."
  ([spec-ns x depth] (walk-from spec-ns x depth {}))
  ([spec-ns x depth fs]
   (walk (reduce (fn [m [s f]] (assoc-in m [:steps (symbol s) :run] f))
                 (machine-of (symbol spec-ns) (get @registry (symbol spec-ns)) #{})
                 fs)
         x depth)))

(defn run-shown
  "The run of spec-ns's graph from x as it reads: each step and its
  outcome, then the outcome of the spec it ends in."
  [spec-ns x depth]
  (temporal/show-walk (walk-from spec-ns x depth) depth))

(defn pattern-holds?
  "In a law: does the run of spec-ns's graph from x, each step named in
  fs run as its fn there, meet its pattern nm?  A run cut off at depth
  that no continuation would decide throws, and the law is
  inconclusive; a run stopped by a result in none of its step's
  outcomes breaks that step's laws, not this one, unless it already
  broke the pattern (writ.spec.temporal/walk-verdict)."
  [spec-ns nm x depth fs]
  (let [w (walk-from spec-ns x depth fs)
        p (some (fn [[n p]] (when (= nm n) p)) (pattern-names (get @registry (symbol spec-ns))))
        v (temporal/walk-verdict p w #(try ((pred-fn (symbol spec-ns) %1) %2) (catch Throwable _ false)))]
    (when (and (= :inconclusive v) (:cut-off w))
      (throw (ex-info (cut-off-message x depth (:cut-off w)) {:writ/cut-off true})))
    (not= :violated v)))
