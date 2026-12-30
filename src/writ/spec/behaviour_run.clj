(ns writ.spec.behaviour-run
  "Running a behaviour spec's graph through the real fns: a step's
  outcome and value read off its result, the walk of a run from an input
  of at most :depth steps, and the fns walked laws call (visits-tagged?,
  visits-meet?, takes?, pattern-holds?).  A run cut off at :depth makes
  its law inconclusive."
  (:require [clojure.string :as str]
            [writ.spec.behaviour-graph :as bgraph :refer [nested? pattern-names predicates spec-of tagged-as]]
            [writ.spec.check-scope :as scope]
            [writ.spec.env-graph :as env]
            [writ.spec.env-run :as env-run]
            [writ.spec.nondet :as nd]
            [writ.spec.state-search :as ss]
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
   (let [qs (mapv #(if (namespace %) % (symbol (str target) (str %))) (or fs [step]))
         vs (mapv find-var qs)]
     (fn [x]
       ;; a var the target does not define fails by its name, not as a deref of nil
       (when-let [q (some (fn [[q v]] (when-not v q)) (map vector qs vs))]
         (throw (ex-info (str "step `" step "` of " target " has no fn: " (namespace q) " defines no `" (name q) "`")
                         {:step step :target target :var q})))
       (reduce (fn [acc v] ((deref v) acc)) x vs)))))

(def ^:private compiled
  "[spec-ns pred] -> the predicate as a fn, made once, outside a check.  A check keeps its
  own (writ.spec.check-scope), so it reads a fn redefined since the last one."
  (atom {}))

(defn pred-fn
  "Predicate p of spec-ns, a fn form or a spec fn's name, as a fn."
  [spec-ns p]
  (let [made (or (scope/cache ::compiled {}) compiled)]
    (or (get @made [spec-ns p])
        (let [f (binding [*ns* (the-ns spec-ns)]
                  (if (symbol? p) (deref (ns-resolve spec-ns p)) (eval p)))]
          (swap! made assoc [spec-ns p] f)
          f))))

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
     ;; the environment: per step, the events that may arrive there (writ.spec.env-run)
     :env (into {} (for [s (env/env-steps e)] [s (env-run/groups spec-ns e s)]))
     :waits (env/wait-steps e)
     :reactive (env/reactive? e)
     :steps (into {} (for [[step edges] (:behaviour-graph e)]
                       [step (cond-> {:edges edges
                                      :run (cond
                                             (bgraph/join-step? step) nil
                                             (env/wait-step? e step) nil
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

(def env-samples
  "The runs a walk samples from one input of a spec with events, each
  choosing among the actions enabled as quint's simulator does."
  16)

(defn- moves
  "The actions walk w has taken: its steps' outcomes and its events."
  [w]
  (+ (count (:visits w)) (count (:env-visits w))))

(def ^:private max-runs
  "The most runs a walk from one input fans out to, one per choice of
  the first to finish among the steps an `any` starts."
  64)

(def ^:dynamic *vars*
  "While a walk runs, the references of its spec's vars: each step's :seen entry then keeps
  their values as it was entered and as it left them."
  nil)

(defn- run-step
  "Run state w (a walk so far) after step s, of machine steps, runs on
  x: [w' o v], o nil when its result is in none of its outcomes, or [w'
  :cut-off] when a nested spec's run was cut off.  The step is entered
  in w's :trace unless entered? says it already was.  Its :seen entry is
  [s x result], and, where the spec has vars, the vars as it was entered
  and as it left them."
  [steps w s x depth entered?]
  (let [st (get steps s)
        pre (when (seq *vars*) (vars/values-of *vars*))
        r (take-step st x depth)
        seen (fn [res] (if pre [s x res pre (vars/values-of *vars*)] [s x res]))
        w (cond-> w (not entered?) (update :trace conj {:kind :step :step s :v x}))]
    (if (map? r)
      [(-> w (update :seen conj (seen nil)) (assoc :cut-off (:cut-off r))) :cut-off]
      (let [[o v res] r]
        [(cond-> (-> w
                     (update :visits conj [s o])
                     (update :seen conj (seen (if (map? (:run st)) r res)))
                     (update :passed conj v))
           o (update :trace conj {:kind :outcome :step s :outcome o :v v}))
         o v]))))

(defn- branch-action
  "Run state w after one action at step s of a fork's branch, on x: the step's code, or an
  event that arrives there, chosen by rng as at a step outside a fork (walks).  [w' o v
  nxt], nxt the step it goes to; o nil when it stopped (a result in none of the step's
  outcomes, no action enabled) and :cut-off when a nested spec's run was."
  [{:keys [steps env waits]} w s x depth rng]
  (let [c (when-let [gs (get env s)] (env-run/choose rng gs x (not (contains? waits s))))]
    (cond
      (or (nil? c) (:step c))
      (let [[w o v] (run-step steps w s x depth false)]
        [w o v (when (and o (not= :cut-off o)) (get-in steps [s :edges o]))])
      (:none c) [(assoc w (if (:decided? c) :deadlock :stuck-at) s) nil nil nil]
      :else [(-> w
                 (update :trace conj {:kind :step :step s :v x})
                 (update :env-visits (fnil conj []) [s (:event c)])
                 (update :trace conj (cond-> {:kind :outcome :step s :outcome (:event c) :env true :v (:value c)}
                                       (:with c) (assoc :with (:with c)))))
             (:event c) (:value c) (:to c)])))

(defn- branch
  "The run of the branch that starts at step b on x, one action at a time (branch-action),
  to the step of a join it reaches: {:w :member :o :v}, or {:w} when it stopped first (cut
  off, a result in none of a step's outcomes, or no action enabled)."
  [m b x depth n rng]
  (loop [s b, x x, w {:visits [] :seen [] :passed [] :trace []}]
    (let [[w o v nxt] (branch-action m w s x depth rng)]
      (cond (= :cut-off o) {:w w}
            (nil? nxt) {:w w}
            (bgraph/join-step? nxt) {:w w :member s :o o :v v :join nxt}
            (not (symbol? nxt)) {:w w}
            (< (+ n (moves w)) depth) (recur nxt v w)
            :else {:w (assoc w :cut-off nxt)}))))

(defn- joined
  "The run state w with the branches bs, run at once from one value, as
  run: their steps in the order the branches are named, and the join's
  outcome from theirs, :par in the trace for the orders they may run
  in.  [w' join o v], o nil when a branch stopped."
  [{:keys [combine steps]} w bs]
  (let [w' (-> w
               (update :visits into (mapcat (comp :visits :w) bs))
               (update :env-visits (fnil into []) (mapcat (comp :env-visits :w) bs))
               (update :seen into (mapcat (comp :seen :w) bs))
               (update :passed into (mapcat (comp :passed :w) bs))
               (update :trace conj {:par (mapv (comp :trace :w) bs)}))
        cut (some (comp :cut-off :w) bs)
        ;; a branch where nothing was enabled stops the run there
        stop (first (keep #(some (fn [k] (when-let [at (get (:w %) k)] [k at])) [:deadlock :stuck-at]) bs))]
    (cond
      cut [(assoc w' :cut-off cut) nil nil nil]
      stop [(assoc w' (first stop) (second stop)) nil nil nil]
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

(defn- pending-agents
  "The agent vars among refs with an action pending."
  [refs]
  (filter #(and (vars/agent-var? %) (seq (:pending (vars/state-of %)))) refs))

(declare walks*)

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
  ([{:keys [entry steps env waits] :as m} x depth]
   (binding [*vars* (:vars m)]
     (walks* m x depth))))

(defn- walks*
  [{:keys [entry steps env waits] :as m} x depth]
   (letfn [(go [s x w entered?]
             ;; a move is a heartbeat of the law's budget, in its sampled runs (ss/spending)
             (ss/spend!)
             (if-let [gs (get env s)]
               ;; the step or an event: one enabled action, chosen as quint's simulator does
               (let [w (cond-> w (not entered?) (update :trace conj {:kind :step :step s :v x}))
                     c (env-run/choose (:rng w) gs x (not (contains? waits s)) (pending-agents (:vars m)))]
                 (cond
                   (:step c) (let [[w o v] (run-step steps w s x depth true)]
                               (if (= :cut-off o) [w] (follow s o v w)))
                   ;; an agent runs its next action, the run staying where it is
                   (:agent c) (let [a (:agent c)
                                    k (first (first (get-in (vars/state-of a) [:pending])))]
                                (vars/run-next! a)
                                (if (>= (moves w) depth)
                                  [(assoc w :cut-off s)]
                                  (go s x (-> w (update :env-visits (fnil conj []) [s k])
                                              (update :trace conj {:kind :agent :agent (symbol (name (symbol a)))
                                                                   :outcome k :step s}))
                                      true)))
                   (:none c) [(assoc w (if (:decided? c) :deadlock :stuck-at) s)]
                   :else (follow-to (:to c) (:value c)
                                    (-> w (update :env-visits (fnil conj []) [s (:event c)])
                                        (update :trace conj (cond-> {:kind :outcome :step s :outcome (:event c)
                                                                     :env true :v (:value c)}
                                                              (:with c) (assoc :with (:with c))))))))
               (let [[w o v] (run-step steps w s x depth entered?)]
                 (if (= :cut-off o)
                   [w]
                   (follow s o v w)))))
           (follow-to [nxt v w]
             (cond
               (keyword? nxt) [(-> w (assoc :end [nxt v]) (update :trace conj {:kind :end :out nxt :v v}))]
               (>= (moves w) depth) [(assoc w :cut-off nxt)]
               :else (go nxt v w false)))
           (follow [s o v w]
             (let [nxt (when o (get-in steps [s :edges o]))]
               (cond
                 (keyword? nxt) [(-> w (assoc :end [nxt v]) (update :trace conj {:kind :end :out nxt :v v}))]
                 (nil? nxt) [w]
                 (>= (moves w) depth) [(assoc w :cut-off (if (seq? nxt) (second nxt) nxt))]
                 (and (seq? nxt) (= 'all (first nxt)))
                 (let [bs (mapv #(branch m % v depth (moves w) (:rng w)) (rest nxt))
                       [w j o' v'] (joined m w bs)]
                   (if (and o' (not (:cut-off w))) (follow j o' v' w) [w]))
                 (and (seq? nxt) (= 'any (first nxt)))
                 (let [w (update w :trace conj {:par (mapv (fn [b] [{:kind :step :step b :v v}]) (rest nxt))})]
                   (mapcat #(go % v w true) (rest nxt)))
                 :else (go nxt v w false))))]
     (let [w0 {:visits [] :seen [] :passed [] :trace []}
           refs (:vars m)
           vs0 (when (seq refs) (mapv (fn [r] [r (vars/state-of r)]) refs))]
       (if (seq env)
         ;; samples of the environment's choices, each run with its own seed, and each
         ;; from the vars as they were when the walk began, not as the run before left them
         (vec (take max-runs (mapcat (fn [_]
                                       (doseq [[r v] vs0 :when (or (not (vars/agent-var? r)) (vars/held? r))]
                                         (vars/set-var! r v))
                                       (doall (go entry x (assoc w0 :rng (nd/rng (scope/sample-seed x))) false)))
                                     (range env-samples))))
         (vec (take max-runs (go entry x w0 false)))))))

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

(defn take-step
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

(def search-cut-off-note
  "What a law's message says when a search of a graph's states could not finish
  (writ.spec.liveness), by which it is told apart."
  ss/search-cut-off-note)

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
        ;; the runs of a spec that never ends are bounded by depth, by design
        ws (cond->> (walks m x depth)
             (:reactive m) (mapv #(cond-> % (:cut-off %) (-> (dissoc :cut-off) (assoc :bounded true)))))]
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
  input and its result, and, where the spec has vars, of the vars as the
  step was entered and as it left them?  A run cut off before it ends
  throws, as for visits-tagged?."
  [spec-ns s f x depth check]
  (let [s (symbol s)
        ws (visits spec-ns s f x depth)
        ok? (every? (fn [w] (every? (fn [[s' in r pre post :as seen]]
                                      (or (not= s s') (if (< 3 (count seen)) (check in r pre post) (check in r))))
                                    (:seen w)))
                    ws)]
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
  (let [thrown (some (fn [[_ v]] (when (and (string? v) (or (str/includes? v cut-off-note) (str/includes? v search-cut-off-note)))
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

(defn- sampled-walks
  "walks-from, for a law whose search could not finish: the sampled runs spend the law's
  budget for them (ss/spending), and one that runs out of it throws, so the law is
  inconclusive, never passed."
  [spec-ns x depth fs]
  (try (ss/spending #(walks-from spec-ns x depth fs))
       (catch clojure.lang.ExceptionInfo ex
         (if (ss/budget-stop? ex)
           (throw (ex-info (str "from " (pr-str x) " it " search-cut-off-note ", nor its sampled runs: "
                                (ex-message ex))
                           {:writ/cut-off true}))
           (throw ex)))))

(defn- walk-from
  "The first of walks-from."
  ([spec-ns x depth] (walk-from spec-ns x depth {}))
  ([spec-ns x depth fs] (first (walks-from spec-ns x depth fs))))

(declare run-trace* env-search)

(defn run-trace
  "The run of spec-ns's graph from x, cut off at depth, as a writ.trace:
  each step entered with its value, its outcome, and the outcome of the
  spec it ends in.  For pattern nm, of a graph with steps at once, the
  order of a run that breaks it (meta :order true)."
  ([spec-ns x depth] (run-trace spec-ns x depth nil))
  ([spec-ns x depth nm]
   (let [e (get @registry (symbol spec-ns))
         p (when (string? nm) (some (fn [[n p]] (when (= nm n) p)) (pattern-names e)))
         r (when (and (env/env? e) (or p (= :deadlock nm))) (env-search spec-ns x depth p {}))]
     (if (= :violated (:verdict r))
       ;; the shortest run the search found to the violation
       (trace/trace (cond-> {:source :search :kind (if (:loop r) :lasso :run) :spec (symbol spec-ns) :in x
                             :states (:states r)}
                      (string? nm) (assoc :pattern nm)
                      (:deadlock r) (assoc :deadlock (:deadlock r))
                      (= :end (:kind (peek (:positions r)))) (assoc :end [(:out (peek (:positions r))) (:v (peek (:positions r)))]))
                    (trace/states-of (:positions r))
                    {:loop (:loop r)})
       (run-trace* spec-ns x depth nm)))))

(defn- run-trace*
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

(defn env-moves
  "The moves of machine m from step s on x, for writ.spec.env-run/search and
  writ.spec.liveness's state graph:
  the step's code, when it has some, and every event enabled there, each
  {:ps positions :to [step value] | nil}; :stuck when the step's result is
  in none of its outcomes and nothing else is enabled."
  [{:keys [steps env waits] :as m} depth s x]
  (let [st (get steps s)
        along (fn [out nxt v]
                (cond (keyword? nxt) {:ps [out {:kind :end :out nxt :v v}] :to nil}
                      (seq? nxt) (throw (ex-info "steps run at once" {:writ.spec.env-run/open true}))
                      :else {:ps [out {:kind :step :step nxt :v v}] :to [nxt v]}))
        code (when-not (contains? waits s)
               (let [r (take-step st x depth)]
                 (cond (map? r) (throw (ex-info (str "a nested spec's run was cut off at " depth " steps")
                                                {:writ.spec.env-run/open true}))
                       (nil? (first r)) :stuck
                       :else (let [[o v] r]
                               [(along {:kind :outcome :step s :outcome o :v v} (get-in st [:edges o]) v)]))))
        evs (for [{:keys [event to value] p :with} (env-run/enabled (get env s) x)]
              (along (cond-> {:kind :outcome :step s :outcome event :env true :v value} p (assoc :with p))
                     to value))]
    (if (and (= :stuck code) (empty? evs))
      :stuck
      (vec (concat (when (vector? code) code) evs)))))

(defn with-vars-on
  "Position p with the vars vs ({:name value}) on it by symbol, as a trace's states carry
  them."
  [p vs]
  (into p (for [[k v] vs] [(symbol (name k)) v])))

(defn- var-along
  "The move from a position out to nxt with value v and vars vs, the vars on each position."
  [out nxt v vs]
  (let [on #(with-vars-on % vs)]
    (cond (keyword? nxt) {:ps [(on out) (on {:kind :end :out nxt :v v})] :to [nxt [v vs]]}
          (seq? nxt) (throw (ex-info "steps run at once, which the model checker does not take"
                                     {:writ.spec.env-run/open true}))
          :else {:ps [(on out) (on {:kind :step :step nxt :v v})] :to [nxt [v vs]]})))

(defn- var-code-move
  "The move of step s's code from value x, the vars vs set as it runs: a move, :stuck, or
  nil for a wait step."
  [{:keys [steps waits]} refs depth s x vs]
  (when-not (contains? waits s)
    (let [st (get steps s)
          [r vs'] (if (seq refs)
                    (vars/with-vars* (mapv (fn [r] [r (get vs (keyword (name (symbol r))))]) refs)
                                     (fn [] (let [r (take-step st x depth)] [r (vars/values-of refs)])))
                    [(take-step st x depth) vs])]
      (cond (map? r) (throw (ex-info (str "a nested spec's run was cut off at " depth " steps")
                                     {:writ.spec.env-run/open true}))
            (nil? (first r)) :stuck
            :else (let [[o v] r]
                    (var-along {:kind :outcome :step s :outcome o :v v} (get-in st [:edges o]) v vs'))))))

(defn agent-moves
  "The moves of the agents among refs from step (or outcome in :out) s on [x vs]: each
  agent with an action pending runs the first, as the environment may at any time, the run
  staying where it is (writ.spec.vars/run-next!): {:ps [{:kind :agent :agent a :outcome
  action ..}] :to [s [x vs']]}, vs' the vars it leaves.  An action that throws (the agent
  would fail) leaves the search open."
  [refs s x vs]
  (for [r refs
        :when (vars/agent-var? r)
        :let [k (keyword (name (symbol r)))
              [[action]] (get-in vs [k :pending])]
        :when action]
    (let [vs' (vars/with-vars* (mapv (fn [r] [r (get vs (keyword (name (symbol r))))]) refs)
                               (fn [] (try (vars/run-next! r)
                                           (catch clojure.lang.ExceptionInfo t
                                             (throw (ex-info (ex-message t) {:writ.spec.env-run/open true}))))
                                 (vars/values-of refs)))]
      {:ps [(with-vars-on (cond-> {:kind :agent :agent (symbol (name (symbol r))) :outcome action}
                            (keyword? s) (assoc :out s)
                            (symbol? s) (assoc :step s))
                          vs')]
       :to [s [x vs']]})))

(defn var-moves
  "The moves of machine m from step s on [x vs], x the value and vs the vars ({:name
  value}) refs hold: the step's code, when it has some, and every event enabled there, each
  run with the vars set to vs and read after it (an event's guard reads them, its :by may
  update them), each {:ps positions :to [step [value vars]]}, the positions' :v the value
  alone; :stuck when the code's result is in none of its outcomes and nothing else is
  enabled.  From an outcome in :out, where a run ends, only the agents' moves: an agent's
  pending actions still run after the run ends."
  [m refs depth s [x vs]]
  (if (keyword? s)
    (vec (agent-moves refs s x vs))
    (let [code (var-code-move m refs depth s x vs)
          evs (for [{:keys [event to value] p :with vs' :vars} (env-run/enabled (get (:env m) s) x refs vs)]
                (var-along (cond-> {:kind :outcome :step s :outcome event :env true :v value} p (assoc :with p))
                           to value vs'))
          ags (agent-moves refs s x vs)]
      (if (and (= :stuck code) (empty? evs) (empty? ags))
        :stuck
        (vec (concat (when (map? code) [code]) evs ags))))))

(declare env-search*)

(def ^:private searched-already
  "[spec-ns x depth p fs goal-key] -> a search's result: the steps are pure,
  so a law that meets one input again need not search again.  x is keyed by
  state-search/exact-key: a start holding a NaN is met again, and a vector
  is not taken for a list of the same elements.  Outside a check: a check keeps its own
  (writ.spec.check-scope), so it searches the spec and its code as they are loaded now."
  (atom {}))

(defn env-search
  "writ.spec.env-run/search of spec-ns's graph from x: every state a run
  reaches, for pattern p (nil: a deadlock), or a state goal holds of."
  ([spec-ns x depth p fs] (env-search spec-ns x depth p fs nil nil))
  ([spec-ns x depth p fs goal-key goal]
   (let [found (or (scope/cache ::searched {}) searched-already)
         k [spec-ns (ss/exact-key x) depth p fs goal-key (ss/exact-key (some-> (get @registry (symbol spec-ns)) vars/refs-of vars/values-of))]]
     (or (get @found k)
         (let [r (env-search* spec-ns x depth p fs goal)]
           ;; a search its budget cut short says what was left of the budget, not of x
           (when (and (< (count @found) 4096) (not (:limit r)))
             (swap! found assoc k r))
           r)))))

(defn- env-search*
  [spec-ns x depth p fs goal]
  (let [m (reduce (fn [m [s f]] (assoc-in m [:steps (symbol s) :run] f))
                  (machine-of (symbol spec-ns) (get @registry (symbol spec-ns)) #{}) fs)]
    (if (seq (:vars m))
      ;; a state is [step [value vars]], the vars as the law set them to start with
      (let [refs (:vars m)
            vs0 (vars/values-of refs)]
        (env-run/search {:entry (:entry m) :x [x vs0] :p p
                         :goal (when goal (fn [s [y _] ms] (goal s y ms)))
                         :start-position (fn [s [y vs]] (with-vars-on {:kind :step :step s :v y} vs))
                         :moves #(var-moves m refs depth %1 %2)
                         :wait? #(contains? (:waits m) %)
                         :pred #(try ((pred-fn (symbol spec-ns) %1) %2) (catch Throwable _ false))}))
      (env-run/search {:entry (:entry m) :x x :p p :goal goal
                       :moves #(env-moves m depth %1 %2)
                       :wait? #(contains? (:waits m) %)
                       :pred #(try ((pred-fn (symbol spec-ns) %1) %2) (catch Throwable _ false))}))))

(def ^:dynamic *searches*
  "While a law runs, an atom the searches it made are added to, so its
  report can say how many states each explored and give a violation's run."
  nil)

(defn- searched [r]
  (when *searches* (swap! *searches* conj r))
  r)

(defn no-deadlock?
  "In a law: is no run of spec-ns's graph from x deadlocked, at a wait
  step where no event is enabled?  Every state searched when that can
  be done (env-search), else sampled runs, where a run quint's picks may
  have left stuck is not counted as one."
  [spec-ns x depth fs & _uses]
  (let [r (searched (env-search spec-ns x depth nil fs))]
    (case (:verdict r)
      :holds true
      :violated false
      (not-any? :deadlock (sampled-walks spec-ns x depth fs)))))

(defn env-takes?
  "In a law: does some run of spec-ns's graph from x take event ev at
  step s?  Searched, else sampled."
  [spec-ns s ev x depth fs & _uses]
  (let [s (symbol s)
        r (env-search spec-ns x depth nil fs [s ev]
                      (fn [s' _ ms] (and (= s s') (some (fn [{:keys [ps]}] (let [o (first ps)] (and (:env o) (= ev (:outcome o))))) ms))))]
    (case (:verdict r)
      :found true
      (:holds :violated) false
      ;; a witness: the draws try small values and the state's too (env-run/*witness-draws*)
      (boolean (some (fn [w] (some #(= [s ev] %) (:env-visits w)))
                     (binding [env-run/*witness-draws* true] (doall (sampled-walks spec-ns x depth fs))))))))

(declare sampled-pattern-holds?)

(defn pattern-holds?
  "In a law: does the run of spec-ns's graph from x, each step named in
  fs run as its fn there, meet its pattern nm?  A run cut off at depth
  that no continuation would decide throws, and the law is
  inconclusive; a run stopped by a result in none of its step's
  outcomes breaks that step's laws, not this one, unless it already
  broke the pattern (writ.spec.temporal/walk-verdict)."
  [spec-ns nm x depth fs & _uses]
  (let [e (get @registry (symbol spec-ns))
        p (some (fn [[n p]] (when (= nm n) p)) (pattern-names e))
        r (when (env/env? e) (searched (assoc (env-search spec-ns x depth p fs) :pattern nm)))]
    (case (:verdict r)
      :holds true
      :violated false
      (sampled-pattern-holds? spec-ns e p x depth fs))))

(defn- sampled-pattern-holds?
  "pattern-holds? over the runs walked from x: of a spec that never ends,
  each a run of at most depth steps that breaks the pattern or not."
  [spec-ns e p x depth fs]
  (let [ws (if (env/env? e) (sampled-walks spec-ns x depth fs) (walks-from spec-ns x depth fs))
        vs (map (fn [w] [w (temporal/walk-verdict p w #(try ((pred-fn (symbol spec-ns) %1) %2) (catch Throwable _ false)))])
                ws)]
    (if-let [[w] (and (not-any? #(= :violated (second %)) vs)
                      (not (env/reactive? e))
                      (first (filter #(and (= :inconclusive (second %)) (:cut-off (first %))) vs)))]
      (throw (ex-info (cut-off-message x depth (:cut-off w)) {:writ/cut-off true}))
      (not-any? #(= :violated (second %)) vs))))
