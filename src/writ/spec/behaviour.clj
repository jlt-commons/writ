(ns writ.spec.behaviour
  "Behaviour specs.  A spec whose header gives its interface,

    (spec app.onboarding \"Sign a user up.\"
      {:in  {:request Request}
       :out {:done {:profile Profile} :error {:error Keyword}}})

  has a graph of steps, each mapping its outcomes to the next step or to
  one of the spec's own outcomes:

    (graph
      parse-request    {:ok validate-session, :bad :error}
      validate-session {:authorized fetch-profile, :unauthorized :error}
      fetch-profile    {:found :done, :not-found :error})

  A step is a fn of the target, or another behaviour spec named by its
  target namespace, whose outcomes are its :out keys.  The first entry is
  the graph's entry.  A step's outcome is read from its tagged return:
  [outcome value], or a data constructor named for the outcome
  (:NotFound for :not-found).

  This namespace parses the form, runs its static checks (binding,
  targets, soundness, nesting), reads the routing between the steps from
  the code (writ.spec.routing) and makes its laws: per step, that its
  result is one of its outcomes, over what reaches it; per edge, that some
  input takes it; per route the code decides by data, that it is the
  graph's; and the step laws the spec gives with `ensures`, `when`,
  `changes` and `at`, over what reaches the step."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.arity :as arity]
            [writ.spec.surface :refer [fail! guard-of registry simple-sym? subst-var]]
            [writ.spec.calls :refer [find-cycle reachable]]
            [writ.spec.graph :refer [frame-test]]
            [writ.spec.returns :as returns]
            [writ.spec.routing :as routing]
            [writ.spec.static :refer [refines-of]]))

;; --- the header and the form ------------------------------------------------

(defn behaviour?
  "Is registry entry e a behaviour spec: does its header give :in or :out?"
  [e]
  (or (contains? e :in) (contains? e :out)))

(defn interface!
  "Fail unless opts' :in and :out are maps of keywords; where names the spec."
  [where opts]
  (when (and (contains? opts :in) (not (and (map? (:in opts)) (every? keyword? (keys (:in opts))))))
    (fail! where " :in takes a map of keywords to types, the input's keys, had " (pr-str (:in opts))))
  (when (and (contains? opts :out) (not (and (map? (:out opts)) (seq (:out opts))
                                             (every? keyword? (keys (:out opts))))))
    (fail! where " :out takes a map of outcome keywords to shapes, had " (pr-str (:out opts))))
  (when (and (contains? opts :entry) (not (simple-sym? (:entry opts))))
    (fail! where " :entry names the fn that routes the graph, a symbol, had " (pr-str (:entry opts))))
  (when (and (contains? opts :depth) (not (and (int? (:depth opts)) (pos? (:depth opts)))))
    (fail! where " :depth is the most steps a run of the graph takes, a positive integer, had "
           (pr-str (:depth opts)))))

(defn- concurrent?
  "Is x one of the concurrency forms, (all ...), (any ...) or (join ...)?"
  [x]
  (and (seq? x) (contains? '#{all any join} (first x))))

(defn- refuse-concurrent! [x]
  (fail! "`graph`: `" (pr-str x) "` runs steps at once; all, any and join are not supported yet"))

(defn- target-ok? [t]
  (or (keyword? t) (simple-sym? t)))

(defn- edges!
  "Fail unless edges is step's map of outcome keywords to targets."
  [step edges]
  (when-not (and (map? edges) (seq edges))
    (fail! "`graph`: `" step "` maps its outcomes to targets, {:ok next-step, :bad :error}, had "
           (pr-str edges)))
  (doseq [[o t] edges]
    (when-not (or (keyword? o) (simple-sym? o))
      (fail! "`graph`: `" step "` names an outcome by a keyword, or a state by its type, had "
             (pr-str o)))
    (when (concurrent? t) (refuse-concurrent! t))
    (when-not (target-ok? t)
      (fail! "`graph`: `" step "` sends " o " to " (pr-str t)
             ", which is neither a step nor an outcome keyword"))))

(defn parse-graph
  "The entries of a behaviour `graph` form as [[step {outcome target}] ...],
  in order; the first is the entry."
  [entries]
  (when (or (empty? entries) (odd? (count entries)))
    (fail! "`graph` takes a step and its outcome map, then the next: "
           "(graph parse {:ok check, :bad :error} check {:ok :done}), had "
           (pr-str (cons 'graph entries))))
  (let [pairs (mapv vec (partition 2 entries))]
    (doseq [[step edges] pairs]
      (when (concurrent? step) (refuse-concurrent! step))
      (when-not (simple-sym? step)
        (fail! "`graph`: a step is a fn's name or a spec's namespace, had " (pr-str step)))
      (edges! step edges))
    (when-let [d (first (for [[s c] (frequencies (map first pairs)) :when (> c 1)] s))]
      (fail! "`graph`: `" d "` is given twice; a step's outcomes go in one map"))
    pairs))

;; --- steps and the specs they nest ---------------------------------------------

(defn nested?
  "Does step name another spec, by a namespace (a name with a dot)?"
  [step]
  (str/includes? (name step) "."))

(defn spec-of
  "[spec-ns entry] of the behaviour spec whose target is ns-sym: the one
  named ns-sym-spec if it is one, else any loaded; nil when none is."
  [ns-sym]
  (let [own (symbol (str ns-sym "-spec"))
        find* #(let [e (get @registry own)]
                 (if (and (behaviour? e) (= ns-sym (:target e)))
                   [own e]
                   (first (for [[k e] @registry :when (and (behaviour? e) (= ns-sym (:target e)))] [k e]))))]
    (or (find*)
        (do (try (require own) (catch Throwable _ nil))
            (find*)))))

(defn graph-name
  "The short name of a spec's graph, for its laws: its target's last part."
  [e]
  (symbol (last (str/split (str (:target e)) #"\."))))

(defn step-fns
  "The fns of the target the graph's steps name."
  [e]
  (set (remove nested? (map first (:behaviour-graph e)))))

;; --- static checks ----------------------------------------------------------------

(defn- binding-errors
  "A step names no fn of the target, nor a behaviour spec."
  [e defns]
  (for [[step] (:behaviour-graph e)
        :let [err (if (nested? step)
                    (when-not (spec-of step)
                      (str "step `" step "`: no behaviour spec has `" step "` as its target"))
                    (when-not (or (contains? defns step) (contains? defns (arity/arity-name step 1)))
                      (str "step `" step "`: `" (:target e) "` defines no fn `" step "`")))]
        :when err]
    err))

(defn- target-errors
  "An edge to something that is neither a step nor an outcome in :out."
  [e]
  (let [steps (set (map first (:behaviour-graph e)))
        outs (set (keys (:out e)))]
    (for [[step edges] (:behaviour-graph e), [o t] edges
          :let [err (cond
                      (keyword? t) (when-not (contains? outs t)
                                     (str "step `" step "` sends " o " to " t ", which is not an outcome in :out"))
                      (not (contains? steps t))
                      (str "step `" step "` sends " o " to `" t "`, which is neither a step nor an outcome in :out"))]
          :when err]
      err)))

(defn- edge-list [e]
  (vec (for [[step edges] (:behaviour-graph e), [o t] edges] [step o t])))

(defn- out-errors
  "An outcome in :out that no edge reaches."
  [e]
  (let [reached (set (map #(nth % 2) (edge-list e)))]
    (for [o (sort (keys (:out e))) :when (not (contains? reached o))]
      (str "no edge reaches " o ", an outcome in :out"))))

(defn- soundness-errors
  "A step the first step never leads to, or one from which no outcome of
  the spec can be reached."
  [e]
  (let [es (edge-list e)
        steps (map first (:behaviour-graph e))
        entry (first steps)
        from-entry (reachable es entry)
        outs (set (keys (:out e)))]
    (concat
      (for [s steps :when (not (contains? from-entry s))]
        (str "step `" s "` cannot be reached from `" entry "`, the first step"))
      (for [s steps
            :when (and (contains? from-entry s) (not-any? outs (reachable es s)))]
        (str "from step `" s "` no outcome in :out can be reached"
             (when-let [c (find-cycle es s)] (str ": it loops " (str/join " -> " c))))))))

(defn- nested-specs
  "[target entry] for each spec the graph of spec entry e, of target t,
  nests; e itself where it names t."
  [t e]
  (for [step (map first (:behaviour-graph e))
        :when (nested? step)
        :let [found (if (= step t) [step e] (some->> (spec-of step) second (vector step)))]
        :when found]
    found))

(defn- spec-edges
  "[from nil to] for each spec the spec of target t nests, and theirs."
  [t e]
  (loop [todo [[t e]] seen #{} acc []]
    (if-let [[t e] (first todo)]
      (if (contains? seen t)
        (recur (rest todo) seen acc)
        (recur (concat (rest todo) (nested-specs t e))
               (conj seen t)
               (into acc (for [s (map first (:behaviour-graph e)) :when (nested? s)] [t nil s]))))
      acc)))

(defn- nesting-errors
  "A spec that contains itself, directly or through other specs."
  [e]
  (when-let [c (find-cycle (spec-edges (:target e) e) (:target e))]
    [(str "`" (first c) "` contains itself: " (str/join " -> " c))]))

(defn- nested-outcome-errors
  "A nested step whose edges' outcomes are not exactly its spec's :out keys."
  [e]
  (for [[step edges] (:behaviour-graph e)
        :when (nested? step)
        :let [[_ ie] (spec-of step)]
        :when ie
        :let [outs (set (keys (:out ie)))
              shown (str/join ", " (sort outs))]
        err (concat
              (for [o (sort (keys edges)) :when (not (contains? outs o))]
                (str "step `" step "` maps " o ", which is not an outcome of `" step "` (" shown ")"))
              (for [o (sort outs) :when (not (contains? edges o))]
                (str "step `" step "` leaves out " o ", an outcome of `" step "`")))]
    err))

(defn- input-errors
  "A first step with nothing to say what it takes."
  [e]
  (let [entry (ffirst (:behaviour-graph e))]
    (when (and (not (contains? e :in)) (not (nested? entry))
               (not= 1 (count (:params (get (:anns e) entry)))))
      [(str "the first step `" entry "` takes the spec's input, but the spec gives no :in"
            " and no ann of one argument says what it is")])))

(defn- step-law-errors
  "A step law (`ensures`, `when`, `changes`, `at`) of no step, given twice,
  naming an outcome the step lacks, or a guard or frame on a nested spec,
  whose are its own."
  [e]
  (let [graph (into {} (:behaviour-graph e))
        entry (ffirst (:behaviour-graph e))
        sls (:behaviour-step-laws e)]
    (concat
      (for [{:keys [kind step]} sls
            :when (and (= :at kind) (= entry step) (not-any? #(= entry %) (mapcat vals (vals graph))))]
        (str "`at " step "`: `" step "` is the first step, and what reaches it is the spec's input, "
             "which no code makes; say it in :in instead"))
      (for [[[k st] c] (frequencies (map (juxt :kind :step) sls)) :when (> c 1)]
        (str "`" (name k) " " (if (= :all st) "" st) "` is given twice; a step's go in one form"))
      (for [{:keys [kind step by]} sls
            :when (not= :all step)
            :let [where (str "`" (name kind) " " step "`")
                  edges (get graph step)]
            err (cond
                  (nil? edges) [(str where ": the graph has no step `" step "`")]
                  (and (nested? step) (contains? #{:when :changes} kind))
                  [(str where ": `" step "` is a spec, so its "
                        (if (= :when kind) "guards are" "frame is") " said in it, not here")]
                  :else (for [o (sort (keys by)) :when (not (contains? edges o))]
                          (str where " gives " o ", which is not an outcome of the step in the graph")))]
        err))))

(defn graph-errors
  "What is wrong with behaviour spec e's graph, given the target's defns,
  each a short message naming the step and the problem."
  [e defns]
  (when (:behaviour-graph e)
    (vec (concat (binding-errors e defns)
                 (target-errors e)
                 (out-errors e)
                 (soundness-errors e)
                 (nesting-errors e)
                 (nested-outcome-errors e)
                 (input-errors e)
                 (step-law-errors e)))))

;; --- outcomes: read from the code, or given by predicates ----------------------------

(defn ctor-of
  "The data constructor named for outcome o: :NotFound for :not-found."
  [o]
  (keyword (apply str (map str/capitalize (str/split (name o) #"-")))))

(defn- pred-fn-form
  "Predicate p, a (fn [x] body) or a spec fn's name, as a form of out."
  [p out]
  (if (and (seq? p) (contains? '#{fn fn*} (first p)) (vector? (second p)) (= 1 (count (second p))))
    (subst-var (nth p 2) (first (second p)) out)
    (list p out)))

(defn outcomes-given
  "step -> {outcome pred} from the spec's `outcomes` forms."
  [e]
  (into {} (:behaviour-outcomes e)))

(defn predicates
  "step -> {outcome pred} for each step whose outcome is read by
  predicates on its result: one with `outcomes`, or one with a state,
  a refinement's name, among its outcomes, whose predicate is the
  refinement's.  refs is the spec's refinements by name."
  [e refs]
  (let [given (outcomes-given e)]
    (into {} (for [[step edges] (:behaviour-graph e)
                   :let [states (for [o (keys edges) :when (symbol? o) :let [r (get refs o)] :when r]
                                  [o (list 'fn [(:var r)] (:pred r))])]
                   :when (or (contains? given step) (some symbol? (keys edges)))]
               [step (merge (into {} states) (get given step))]))))

(defn- outcomes-form-errors
  "An `outcomes` of no step, of a nested spec, given twice, or whose
  outcomes are not the step's."
  [e]
  (let [graph (into {} (:behaviour-graph e))]
    (concat
      (for [[s c] (frequencies (map first (:behaviour-outcomes e))) :when (> c 1)]
        (str "`outcomes " s "` is given twice; a step's predicates go in one map"))
      (for [[step preds] (:behaviour-outcomes e)
            :let [edges (get graph step)]
            err (cond
                  (nil? edges) [(str "`outcomes " step "`: the graph has no step `" step "`")]
                  (nested? step) [(str "`outcomes " step "`: `" step "` is a spec, and its outcomes are its :out")]
                  :else (concat
                          (for [o (sort-by str (keys preds)) :when (not (contains? edges o))]
                            (str "`outcomes " step "` gives " o ", which is not an outcome of the step in the graph"))
                          (for [o (sort-by str (keys edges)) :when (and (keyword? o) (not (contains? preds o)))]
                            (str "`outcomes " step "` leaves out " o ", an outcome of the step in the graph"))))]
        err))))

(defn- state-errors
  "A state outcome that names no refinement, and a keyword outcome beside
  states with no predicate."
  [e refs]
  (let [given (outcomes-given e)]
    (for [[step edges] (:behaviour-graph e)
          :when (some symbol? (keys edges))
          o (sort-by str (keys edges))
          :let [err (cond
                      (and (symbol? o) (not (contains? refs o)))
                      (str "step `" step "` names outcome `" o "`, which is no refinement or data constructor of the spec")
                      (and (keyword? o) (not (contains? given step)))
                      (str "step `" step "` names states as outcomes, so " o " needs a predicate too: (outcomes "
                           step " {" o " pred})"))]
          :when err]
      err)))

(defn- tagged-as
  "The outcome among outcomes tag reads as: itself, or its constructor's."
  [outcomes tag]
  (some #(when (or (= tag %) (and (keyword? %) (= tag (ctor-of %)))) %) outcomes))

(defn- read-step
  "What the return paths ps of step, with edges, say: :errors, and :open,
  the paths the code does not show.  An outcome whose edge goes to a step
  the code calls is given by that call."
  [step edges ps]
  (let [outs (keys edges)
        called (set (keep :call ps))
        tagged (filter :tag ps)
        plain (filter :plain ps)
        open (filter :open ps)
        tag-eg (or (some #(when (keyword? %) %) (sort-by str outs)) :ok)
        fix (str "tag its returns, [" tag-eg " value], or give its outcomes, (outcomes " step " {" tag-eg " pred, ...})")]
    {:open (vec open)
     :errors (concat
               (for [[t [p]] (sort-by (comp str key) (group-by :tag tagged))
                     :when (not (tagged-as outs t))]
                 (str "step `" step "` can return " t ", which has no edge: " (returns/show-path p)))
               (cond
                 (and (empty? tagged) (empty? called) (empty? open) (seq plain))
                 [(str "step `" step "` returns no tagged value, as " (returns/show-path (first plain)) ": " fix)]
                 (seq plain)
                 [(str "step `" step "` returns a value tagged with no outcome, " (returns/show-path (first plain))
                       ": " fix)])
               (when (and (empty? open) (seq tagged))
                 (for [o (sort-by str outs)
                       :when (not (contains? called (get edges o)))
                       :when (not-any? #(= o (tagged-as outs (:tag %))) tagged)]
                   (str "step `" step "` maps " o ", but no return path of its code gives it"))))}))

(defn outcome-reading
  "What the code of each fn step of behaviour spec e says of its
  outcomes, given the target's lowered defns (writ.spec.returns) and the
  spec's refinements: {:errors [msg] :open [{:step :paths}]}, :open the
  steps whose outcomes the code does not show on every path, which only
  the laws then check."
  [e defns refs]
  (if-not (:behaviour-graph e)
    {:errors [] :open []}
    (let [pred-steps (predicates e refs)
          read (for [[step edges] (:behaviour-graph e)
                     :when (and (not (nested? step)) (not (contains? pred-steps step)))
                     :let [ps (returns/step-returns (:target e) step defns {:steps (step-fns e)})]
                     :when ps]
                 (assoc (read-step step edges ps) :step step :read (set (keep :tag ps))))]
      {:errors (vec (concat (outcomes-form-errors e) (state-errors e refs) (mapcat :errors read)))
       :open (vec (for [{:keys [step open] :as r} read :when (seq open)]
                    {:step step :law (symbol (str (graph-name e) ":" step))
                     :paths open :partly (boolean (seq (:read r)))}))})))

(defn spec-errors
  "What is wrong with behaviour spec e's graph that needs no code to see,
  given the spec's refinements: its edges' targets, the outcomes in :out
  no edge reaches, soundness, nesting, the first step's input, and the
  `outcomes` and state outcomes.  A spec is checked alone with these
  before its target is written."
  [e refs]
  (when (:behaviour-graph e)
    (vec (concat (target-errors e)
                 (out-errors e)
                 (soundness-errors e)
                 (nesting-errors e)
                 (nested-outcome-errors e)
                 (input-errors e)
                 (outcomes-form-errors e)
                 (state-errors e refs)))))

;; --- routing: where the code routes the graph, and how --------------------------------

(defn graph-info
  "Behaviour spec e's graph as writ.spec.routing reads it, given the
  target's lowered defns."
  [e defns]
  (let [graph (into {} (:behaviour-graph e))
        preds (predicates e (refines-of e))]
    {:target (:target e) :defns defns :graph graph
     :entry-step (ffirst (:behaviour-graph e))
     :steps (step-fns e)
     :outcomes (into {} (for [[s edges] graph] [s (set (keys edges))]))
     :preds (into {} (for [[s ps] preds]
                       [s (into {} (for [[o p] ps] [o (fn [c] (pred-fn-form p c))]))]))
     :ctor-of ctor-of :gname (graph-name e) :entry (:entry e)}))

(defn routing
  "Where behaviour spec e's graph is routed in its code, the transitions
  the code makes and what is wrong with them (writ.spec.routing/extract).
  defns are the target's lowered defns (writ.spec.returns/target-defns)."
  ([e] (routing e (returns/target-defns (:target e))))
  ([e defns] (routing/extract (graph-info e defns))))

;; --- running the graph ------------------------------------------------------------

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

(declare walk)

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

(defn walk
  "A run of machine m from x of at most depth steps: {:visits [[step
  outcome] ...] :seen [[step input result] ...] :end [outcome value]},
  :end nil when a step's result is in none of its outcomes, and :cut-off,
  the step the run was at, when it took depth steps and reached no
  outcome of the spec."
  ([m x] (walk m x default-depth))
  ([{:keys [entry steps]} x depth]
   (loop [s entry, x x, visits [], seen []]
     (let [st (get steps s)
           r (take-step st x depth)]
       (if (map? r)
         {:visits visits :seen (conj seen [s x nil]) :cut-off (:cut-off r)}
         (let [[o v res] r
               visits (conj visits [s o])
               seen (conj seen [s x (if (map? (:run st)) r res)])
               nxt (when o (get (:edges st) o))]
           (cond (keyword? nxt) {:visits visits :seen seen :end [nxt v]}
                 (nil? nxt) {:visits visits :seen seen}
                 (< (count visits) depth) (recur nxt v visits seen)
                 :else {:visits visits :seen seen :cut-off nxt})))))))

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

;; --- the laws ----------------------------------------------------------------------

(defn- entry-type
  "The type of the input the graph starts from: :in, or the first step's
  ann, or its nested spec's :in."
  [e]
  (let [entry (ffirst (:behaviour-graph e))]
    (cond (contains? e :in) (:in e)
          (nested? entry) (:in (second (spec-of entry)))
          :else (first (:params (get (:anns e) entry))))))

;; --- the inputs that reach a step ------------------------------------------------------
;;
;; A step's laws range over the values that reach it.  The first step's are
;; :in, and a step with an ann of one parameter has them by its type.  Any
;; other step's are the values its upstream edges carry: a law over :in that
;; runs each path from the first step to it, one hop per edge, and checks
;; the step on what arrives.  A hop runs the upstream step, tests its result
;; for the edge's outcome and passes on its value; where the steps call
;; each other, a hop is the upstream step's code path that calls this one,
;; its tests and the argument it passes.  The law names the target's fns
;; and the spec's predicates only, so the kernel can check it.  A step a
;; loop leads to, or one behind a nested spec, has no finite set of paths:
;; its laws walk the graph, and are only tested.

(def ^:private max-paths
  "The most paths into a step its law runs before it walks the graph."
  16)

(defn- tag-test
  "The test that form r is tagged with one of outcomes."
  [outcomes r]
  (list 'and (list 'vector? r)
        (list 'contains? (set (mapcat (juxt identity ctor-of) outcomes)) (list 'first r))))

(defn- tagged
  "The test that out is tagged with one of outcomes."
  [outcomes]
  (tag-test outcomes 'out))

(defn- pairs?
  "Does every return path of step give a pair, [tag value]?"
  [e defns step]
  (let [ps (returns/step-returns (:target e) step defns {:steps (step-fns e)})]
    (boolean (and (seq ps)
                  (every? #(and (:tag %) (vector? (:form %)) (= 2 (count (:form %)))) ps)))))

(defn- value-form
  "What tagged result r passes along an edge (value-of): its second item
  when the step's every return is a pair."
  [pairs? r]
  (if pairs?
    (list 'nth r 1)
    (list 'if (list '= 2 (list 'count r)) (list 'nth r 1)
          (list 'if (list '= 1 (list 'count r)) nil (list 'vec (list 'rest r))))))

(defn- outcome-hop
  "The hop along edge (from, o) when from's result is its outcome: run
  it, test the result for o, pass on its value."
  [{:keys [preds pairs]} from o]
  (if-let [p (get-in preds [from o])]
    {:from from :run (fn [r] (pred-fn-form p r)) :value identity}
    {:from from :run (fn [r] (tag-test [o] r)) :value (fn [r] (value-form (get pairs from) r))}))

(defn- show-closed [p] (routing/show p))

(defn- as-law-form
  "Closed form f of the target's code as a law may say it, or nil when it
  cannot: one that holds a value the code does not show (a loop's own
  binding).  A private var of the target is named as the code names it,
  and evaluated through its var (laws/eval-in).  A map pattern's conversion of a seq, which
  calls apply, is a throw: a law's values are maps there, never seqs."
  [f]
  (let [conv? (fn [x] (and (seq? x) (= 'if (first x)) (= 4 (count x))
                           (= (list 'clojure.core/seq? (nth x 3)) (second x))
                           (some #(= % (list 'clojure.core/apply 'clojure.core/hash-map (nth x 3)))
                                 (tree-seq coll? seq (nth x 2)))))
        g (walk/prewalk (fn [x] (if (conv? x)
                                  (list 'if (second x) '(throw (ex-info "a seq read as a map" {})) (nth x 3))
                                  x))
                        f)]
    (when-not (some #(= returns/opaque %) (tree-seq coll? seq g))
      g)))

(defn- code-hops
  "The hops from step `from` to step `to` that the steps' own code makes:
  one per call path, its tests and the argument it passes, closed over
  from's parameter."
  [{:keys [routing defns]} from to]
  (let [[param :as ps] (returns/params-of defns from)]
    (when (= 1 (count ps))
      (for [{:keys [path call by] f :from t :to how :how} (:transitions routing)
            :when (and (= from f by) (= to t) (= :call how))
            :let [c (or call (first (filter #(= to (returns/step-of %))
                                            (returns/step-calls {:steps #{to}} (:closed path)))))]
            :when c
            :let [h (as-law-form [(vec (:conds path)) (second c)])]]
        (if h
          {:from from :param param :conds (first h) :arg (second h)}
          {:from from :unstated (str "the code that calls it reads what a law cannot name: " (show-closed path))})))))

(defn- chained?
  "Does step call others in its own code, so its result is not its
  outcome?"
  [{:keys [routing]} step]
  (boolean (some #(and (= step (:from %) (:by %)) (= :call (:how %))) (:transitions routing))))

(defn- any-chained?
  "Does some step call others in its own code?"
  [{:keys [routing]}]
  (boolean (some #(and (= (:from %) (:by %)) (= :call (:how %))) (:transitions routing))))

(defn- hops-into
  "The hops that arrive at step: one per upstream edge, or per call path
  of an upstream step that calls it."
  [{:keys [e] :as ctx} step]
  (for [[from edges] (:behaviour-graph e)
        :when (not (nested? from))
        [o t] (sort-by (comp str key) edges)
        :when (= t step)
        h (if (chained? ctx from)
            (distinct (code-hops ctx from step))
            [(outcome-hop ctx from o)])]
    h))

(defn- passes-on?
  "Does step pass on, along its edge for outcome o, the input it was
  given, unchanged: every return path of its own code tagged o returns
  [o in], in its parameter (read as a map, when it destructures one)?
  Not for a step that calls others, or one read by predicates."
  [{:keys [defns preds e pairs] :as ctx} step o]
  (let [[param :as ps] (returns/params-of defns step)
        in? (fn [v] (or (= param v)
                        (and (seq? v) (= 'if (first v)) (= 4 (count v)) (= param (nth v 3))
                             (= (list 'clojure.core/seq? param) (second v)))))]
    (and (= 1 (count ps)) (get pairs step) (not (get preds step)) (not (chained? ctx step))
         (let [os (filter #(or (= o (:tag %)) (= (:tag %) (ctor-of o)))
                          (returns/step-returns (:target e) step defns {:steps (step-fns e)}))]
           (and (seq os) (every? #(in? (second (:closed %))) os))))))

(defn- loop-into
  "A loop among the steps that lead to step that may change what it
  passes round, as a list of steps, or nil.  A loop whose every edge
  passes on its input unchanged (passes-on?) brings the steps on it no
  input that did not reach them by a path that does not go round it."
  [{:keys [e] :as ctx} step]
  (let [es (for [[s edges] (:behaviour-graph e), [o t] edges :when (symbol? t)] [s o t])
        ups (set (filter #(contains? (reachable es %) step) (map first (:behaviour-graph e))))
        es (filter (fn [[a _ b]] (and (ups a) (ups b))) es)
        changes (remove (fn [[a o b]] (and (not (nested? a)) (contains? (reachable es b) a) (passes-on? ctx a o))) es)
        ;; a loop through an edge that changes what it passes on
        through (first (for [[a _ b] changes
                             :when (contains? (reachable es b) a)
                             :let [c (find-cycle es b)]
                             :when c]
                         c))]
    through))

(defn- same-laws
  "Where a loop that passes on its input leads to step (passes-on?), the
  laws that it does: for each of step's own edges on such a loop, every
  input that reaches step and takes it is passed on unchanged."
  [{:keys [e pairs] :as ctx} step closure]
  (let [es (for [[s edges] (:behaviour-graph e), [o t] edges :when (symbol? t)] [s o t])
        gname (graph-name e)]
    (for [[s o t] es
          :when (and (= s step) (contains? (reachable es t) s) (passes-on? ctx s o))]
      {:name (symbol (str gname ":" s ":" (name o) "#same"))
       :oid (str "behaviour." gname "." s "." (name o) ".same")
       :prop (closure (fn [x] (list 'let ['out (list s x)]
                                    (list 'if (tag-test [o] 'out)
                                          (list '= (value-form (get pairs s) 'out) x)
                                          true))))
       :explain (str s "'s " o " goes round a loop, which brings the steps on it nothing new only if "
                     s " passes on the input it was given, unchanged")})))

(defn- paths-into
  "The paths from the first step to step, each a vector of hops, or
  {:walk why} when they are not a finite few.  Only paths that come to
  no step twice: a loop that passes on its input brings nothing more."
  [{:keys [e] :as ctx} step]
  (let [entry (ffirst (:behaviour-graph e))]
    (if-let [c (loop-into ctx step)]
      {:walk (str "a loop leads to it, " (str/join " -> " c))}
      (letfn [(into-step [s seen]
                (if (= s entry)
                  [[]]
                  (for [h (hops-into ctx s)
                        :when (not (contains? seen (:from h)))
                        p (into-step (:from h) (conj seen (:from h)))]
                    (conj p h))))]
        (let [nested-up (some (fn [[from edges]] (and (nested? from) (some #(= step %) (vals edges))))
                              (:behaviour-graph e))
              ps (when-not nested-up (vec (take (inc max-paths) (into-step step #{step}))))]
          (cond nested-up {:walk "a nested spec leads to it"}
                (some :unstated (apply concat ps)) {:none (:unstated (first (filter :unstated (apply concat ps))))}
                (empty? ps) {:walk "no path from the first step reaches it"}
                (> (count ps) max-paths) {:walk (str "more than " max-paths " paths lead to it")}
                :else {:paths ps}))))))

(defn- run-hops
  "Form running hops from input x to (end x'), in mode :all (each path's
  arrival meets end) or :some (one does)."
  [hops x end mode n]
  (if-let [{:keys [from run value param conds arg]} (first hops)]
    (let [x' (symbol (str "in__" n))
          next* (list 'let [x' (if run (value (symbol (str "r__" n))) arg)]
                      (run-hops (rest hops) x' end mode (inc n)))
          test (if run (run (symbol (str "r__" n))) (cons 'and conds))]
      (list 'let (if run [(symbol (str "r__" n)) (list from x)] [param x])
            (if (= :all mode) (list 'if test next* true) (list 'and test next*))))
    (end x)))

(defn- reach
  "How step's laws range over what reaches it: {:type T} for the first
  step and one with an ann, {:paths [...] :type :in-type} for one whose
  inputs are composed from the first step's, or {:walk why}."
  [ctx i step]
  (let [{:keys [e]} ctx]
    (cond
      ;; what comes round a loop to the first step is more than :in
      (and (zero? i) (loop-into ctx step))
      {:walk (str "a loop leads to it, " (str/join " -> " (loop-into ctx step)))}
      (zero? i) {:type (entry-type e) :paths [[]]}
      (= 1 (count (:params (get (:anns e) step)))) {:type (first (:params (get (:anns e) step))) :paths [[]]}
      :else (let [r (paths-into ctx step)]
              (if (or (:walk r) (:none r)) r (assoc r :type (entry-type e)))))))

(defn- reach-of
  "reach, where a walk of the graph cannot stand in: the steps call each
  other, so a step's result is not its outcome, and a walk would not
  follow them.  Then {:none why}: the step has no laws over its inputs."
  [ctx i step]
  (let [r (reach ctx i step)]
    (if (and (:walk r) (any-chained? ctx))
      {:none (:walk r)}
      r)))

(defn- step-props
  "[closure-of exists-of] for step: given a test on its result `out` (or
  a fn of the arriving input's form to a test), the props that every
  input reaching it / some input meets it.  The walk's props take the
  outcome itself, not a test."
  [spec-ns ctx step {:keys [type paths walk]} depth]
  (if walk
    (let [t (entry-type (:e ctx))]
      [(fn [_] (list 'forall ['in t] (list `visits-tagged? (str spec-ns) (str step) step 'in depth)))
       (fn [o] (list 'exists ['in t] (list `takes? (str spec-ns) (str step) step o 'in depth)))])
    (let [end (fn [test] (if (fn? test) test (fn [x] (list 'let ['out (list step x)] test))))
          body (fn [test mode]
                 (let [fs (map #(run-hops % 'in (end test) mode 1) paths)]
                   (if (next fs) (cons (if (= :all mode) 'and 'or) fs) (first fs))))]
      [(fn [test] (list 'forall ['in type] (body test :all)))
       (fn [test] (list 'exists ['in type] (body test :some)))])))

(defn- pred-laws
  "The laws of a step read by predicates preds: one of them holds of
  every result, no two at once, and each of some."
  [{:keys [base oid closure exists walk]} step preds]
  (let [outs (sort-by str (keys preds))
        test-of #(pred-fn-form (get preds %) 'out)
        pairs (for [[i a] (map-indexed vector outs), b (drop (inc i) outs)] [a b])]
    (concat
      [{:name (symbol base) :oid oid
        :prop (closure (cons 'or (map test-of outs)))
        :explain (str "every result of " step " must be in one of its outcomes, "
                      (str/join " or " outs) ", by their predicates")}]
      (when-not walk
        (for [[k [a b]] (map-indexed vector pairs)]
          {:name (symbol (str base "#cases" (when (next pairs) (str "." (inc k)))))
           :oid (str oid ".cases" (when (next pairs) (str "." (inc k))))
           :prop (closure (list 'not (list 'and (test-of a) (test-of b))))
           :explain (str "the predicates of " a " and " b " both hold of a result of " step
                         ": a result is in one outcome")}))
      (for [o outs]
        {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o))
         :prop (exists (if walk o (test-of o)))
         :explain (str "the graph says " step " can give " o ", but no generated input makes it")}))))

(defn- run-outcomes
  "The outcomes a call of step can give back, where it calls other steps:
  the outcomes of the steps whose results it returns (the routing's
  :exits)."
  [{:keys [routing]} step]
  (sort-by str (distinct (map second (get-in routing [:exits step])))))

(defn- path-test
  "The test that step's own code takes a path giving outcome o: one of
  the routing's paths from it, its own code's."
  [{:keys [routing]} step o]
  (let [cs (distinct (for [{:keys [from outcome path by]} (:transitions routing)
                           :when (and (= step from by) (= o outcome))]
                       (as-law-form (cons 'and (:conds path)))))]
    (when (and (seq cs) (every? some? cs)) (if (next cs) (cons 'or cs) (first cs)))))

(defn- chained-laws
  "The laws of a step that calls others: its run ends in one of the
  outcomes of the steps it leads to, and each of its edges is taken by
  some input that reaches it, by the code path that takes it."
  [{:keys [base oid closure exists]} ctx step edges]
  (let [outs (run-outcomes ctx step)
        [param :as ps] (returns/params-of (:defns ctx) step)
        own (set (keep (fn [[s o]] (when (= s step) o)) (get-in ctx [:routing :exits step])))]
    (cons {:name (symbol base) :oid oid
           :prop (closure (tagged outs))
           :explain (str "every input that reaches " step " must end its run in one of "
                         (str/join " or " outs) ", as [outcome value]")}
          (for [o (sort-by str (keys edges))
                :let [t (path-test ctx step o)
                      ;; an outcome it gives back for another fn to route
                      t (cond t (when (= 1 (count ps)) (fn [x] (list 'let [param x] t)))
                              (contains? own o) (tagged [o]))]
                :when t]
            {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o))
             :prop (exists t)
             :explain (str "the graph says " step " can give " o ", but no generated input makes its code take it")}))))

;; --- step laws: ensures, when, changes, at -------------------------------------------
;;
;; Each is a law over the inputs that reach the step, made with the same
;; closure as the step's own laws: composed from :in where its outcome
;; laws are, walked where they walk.  A law's test is a form of the
;; arriving input x and the step's result `out`: on the outcome it names,
;; the predicate holds of x and of what the step passes on.

(defn- apply-pred
  "Form applying predicate p to the forms args, as many as it takes: a fn
  form's parameters replaced by them, all at once, or a call of a fn's
  name with as many as its kind gives (n)."
  [p args n]
  (if (seq? p)
    (let [k (count (second p))] (guard-of p (take k args)))
    (list* p (take n args))))

(def ^:private arity-of {:ensures 2 :when 1 :changes 2 :at 1})

(defn- check-of
  "The test step law sl (its kind, and the predicate or keys pred) makes
  of input x and value v."
  [{:keys [kind]} pred x v]
  (case kind
    :changes (frame-test pred v x)
    (apply-pred pred [x v] (arity-of kind))))

(defn- step-law-items
  "[{:kind k :outcome o :pred p :name law-name}] for step: one per outcome
  a law of e names, o nil for one of every outcome; each `at`, the
  step's own and every step's, joined into one."
  [e gname step]
  (let [sls (:behaviour-step-laws e)
        graph (:behaviour-graph e)
        ;; the value entering the first step is :in, which no code makes,
        ;; unless an edge leads back to it
        outside? (and (= step (ffirst graph)) (not-any? #(= step %) (mapcat (comp vals second) graph)))
        ats (for [{:keys [kind all] st :step} sls
                  :when (and (= :at kind) (or (= st step) (and (= :all st) (not outside?))))]
              all)
        base (str gname ":" step)]
    (concat
      (for [{:keys [kind all by] st :step} sls
            :when (and (= st step) (not= :at kind))
            [o p] (if by (sort-by (comp str key) by) [[nil all]])]
        {:kind kind :outcome o :pred p
         :name (str base (when o (str ":" (name o))) ":" (name kind))
         :oid (str "behaviour." gname "." step (when o (str "." (name o))) "." (name kind))})
      (when (seq ats)
        [{:kind :at :preds ats :name (str base ":at") :oid (str "behaviour." gname "." step ".at")}]))))

(defn- step-law-explain
  "What a step law's failure says, in the voice of the step's own laws."
  [{:keys [kind outcome pred preds]} step]
  (let [show #(pr-str (if (seq? %) (nth % 2) %))
        on (if outcome (str " and gives " outcome) "")]
    (case kind
      :ensures (str "every input that reaches " step on " must meet its ensures, " (show pred)
                    (when (seq? pred)
                      (let [[a b] (second pred)] (str ", where " a " is its input and " b " what it passes on"))))
      :when (str step " may give " outcome " only when " (show pred)
                 " holds, but an input that reaches it gives it while the guard is false")
      :changes (str (if outcome (str "when it gives " outcome ", ") "") step " may change only "
                    (str/join ", " (map pr-str pred)) " of the map it is given, and must pass on everything else as it was")
      :at (str "every value that reaches " step " must meet " (str/join " and " (map show preds))))))

(defn- outcome-test
  "[test value] for outcome o (nil, any of outcomes) of step's result
  `out`: by its predicate or its tag."
  [{:keys [preds pairs]} step outcomes o]
  (if-let [ps (get preds step)]
    [(if o (pred-fn-form (get ps o) 'out) true) 'out]
    [(tag-test (if o [o] outcomes) 'out) (value-form (get pairs step) 'out)]))

(defn- result-body
  "Step law item it as a test of input x and the step's result `out`."
  [ctx step outcomes it x]
  (if (= :at (:kind it))
    (let [ts (map #(apply-pred % [x] 1) (:preds it))] (if (next ts) (cons 'and ts) (first ts)))
    (let [[t v] (outcome-test ctx step outcomes (:outcome it))
          c (check-of it (:pred it) x v)]
      (if (true? t) c (list 'if t c true)))))

(defn- chained-body
  "Step law item it of step, which calls the steps it leads to in its own
  code, as a fn of the arriving input's form: on each code path that
  takes an edge it names, its test of the input and what the path passes
  on; nil, with why, when a path reads what a law cannot name or an
  edge is not one its code takes."
  [{:keys [routing defns] :as ctx} step edges it]
  (let [own (set (keep (fn [[s o]] (when (= s step) o)) (get-in routing [:exits step])))
        [param :as ps] (returns/params-of defns step)
        obs (for [o (if (:outcome it) [(:outcome it)] (sort-by str (keys edges)))
                  :let [t (get edges o)
                        hops (when (and (symbol? t) (not (nested? t))) (distinct (code-hops ctx step t)))]]
              (cond
                (some :unstated hops) {:why (:unstated (first (filter :unstated hops)))}
                (seq hops) {:fs (for [{:keys [conds arg]} hops]
                                  (fn [x] (list 'let [param x]
                                                (list 'if (cons 'and conds) (check-of it (:pred it) x arg) true))))}
                (contains? own o) {:fs [(fn [x] (list 'let ['out (list step x)]
                                                      (list 'if (tag-test [o] 'out)
                                                            (check-of it (:pred it) x (value-form false 'out)) true)))]}
                :else {:why (str "no code path of `" step "` that gives " o " is one writ reads")}))]
    (cond
      (not= 1 (count ps)) {:why (str "`" step "` takes " (count ps) " arguments")}
      (some :why obs) {:why (:why (first (filter :why obs)))}
      :else (let [fs (mapcat :fs obs)]
              {:f (fn [x] (let [ts (map #(% x) fs)] (if (next ts) (cons 'and ts) (first ts))))}))))

(defn- interface-laws
  "The laws of item it, an ensures on nested step, against that spec's
  interface alone: for every value of its :in and of each outcome's :out
  shape, the relation holds.  One per outcome."
  [gname step outs it]
  (let [[_ ie] (spec-of step)
        in-t (entry-type ie)
        shown (pr-str (if (seq? (:pred it)) (nth (:pred it) 2) (:pred it)))]
    (for [o (if (:outcome it) [(:outcome it)] outs)]
      {:name (symbol (if (:outcome it) (:name it) (str gname ":" step ":" (name o) ":ensures")))
       :oid (str "behaviour." gname "." step "." (name o) ".ensures")
       :prop (list 'forall ['in in-t 'out (get (:out ie) o)] (check-of it (:pred it) 'in 'out))
       ;; about the nested spec's interface, not the code
       :guard-law true :step-of gname
       :explain (str "the graph relies on " step "'s ensures for " o ", " shown
                     ", but its :out interface does not promise it: some value of its :in and of "
                     o "'s shape break it")})))

(defn- item-laws
  "{:laws [...]} of step law item it of step, over what reaches it, r,
  closed by closure; or {:note why} when it is not checked."
  [{:keys [e gname] :as ctx} {:keys [spec-ns depth step edges r closure]} it]
  (let [outs (sort-by str (keys edges))
        law (fn [prop] {:name (symbol (:name it)) :oid (:oid it) :prop prop
                        :explain (step-law-explain it step)})
        body (fn [x] (result-body ctx step outs it x))]
    (cond
      (and (nested? step) (= :ensures (:kind it))) {:laws (interface-laws gname step outs it)}
      (:none r) {:note (:none r)}
      (:walk r) {:laws [(assoc (law (list 'forall ['in (entry-type e)]
                                          (list `visits-meet? (str spec-ns) (str step) (when-not (nested? step) step)
                                                'in depth (list 'fn ['in__0 'out] (body 'in__0)))))
                               :walked (:walk r))]}
      (= :at (:kind it)) {:laws [(law (closure body))]}
      (chained? ctx step) (let [{:keys [f why]} (chained-body ctx step edges it)]
                            (if f {:laws [(law (closure f))]} {:note why}))
      :else {:laws [(law (closure (fn [x] (list 'let ['out (list step x)] (body x)))))]})))

(defn- step-law-laws
  "The step laws of fn or nested step over what reaches it, r (reach-of),
  closed by closure: {:laws [...] :notes [why ...]}."
  [spec-ns {:keys [e gname] :as ctx} depth step edges r closure]
  (reduce (fn [acc it]
            (let [{:keys [laws note]} (item-laws ctx {:spec-ns spec-ns :depth depth :step step :edges edges
                                                      :r r :closure closure}
                                                 it)]
              (cond-> (update acc :laws into laws)
                note (update :notes conj (str "`" (:name it) "` is not checked: " note)))))
          {:laws [] :notes []}
          (step-law-items e gname step)))

(defn- step-laws
  "The laws of fn step: its result is one of its outcomes, and each is given."
  [spec-ns ctx depth [i [step edges]]]
  (let [{:keys [gname preds]} ctx
        r (reach-of ctx i step)
        [closure exists] (step-props spec-ns ctx step r depth)
        walk (:walk r)
        outs (sort-by str (keys edges))
        base (str gname ":" step)
        oid (str "behaviour." gname "." step)
        laws (cond
               (:none r) nil
               (chained? ctx step)
               (when-not walk (chained-laws {:base base :oid oid :closure closure :exists exists} ctx step edges))
               (get preds step)
               (pred-laws {:base base :oid oid :closure closure :exists exists :walk walk} step (get preds step))
               :else
               (cons {:name (symbol base) :oid oid
                      :prop (closure (tagged outs))
                      :explain (str "every input that reaches " step " must give one of its outcomes, "
                                    (str/join " or " outs) ", as [outcome value]")}
                     (for [o outs]
                       {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o))
                        :prop (exists (if walk o (tagged [o])))
                        :explain (str "the graph says " step " can give " o ", but no generated input makes it")})))]
    (concat (cond walk (map #(assoc % :walked walk) laws)
                  (:none r) laws
                  :else (concat laws (same-laws ctx step closure)))
            (:laws (step-law-laws spec-ns ctx depth step edges r closure)))))

(defn- nested-laws
  "The step laws of nested step, at index i of the graph: its ensures,
  against its interface, and what reaches it."
  [spec-ns ctx depth [i [step edges]]]
  (let [r (reach-of ctx i step)
        [closure] (step-props spec-ns ctx step r depth)]
    (step-law-laws spec-ns ctx depth step edges r closure)))

(defn- law-ctx
  "What behaviour spec e's laws are made from: its graph, the target's
  lowered defns, the predicates and the routing."
  ([e] (let [defns (returns/target-defns (:target e))] (law-ctx e defns (routing e defns))))
  ([e defns routed]
   {:e e :gname (graph-name e) :defns defns
    :preds (predicates e (refines-of e))
    :routing routed
    :pairs (into {} (for [s (step-fns e)] [s (pairs? e defns s)]))}))

(defn reach-notes
  "What the report says of behaviour spec e's steps whose laws do not
  range over what reaches them, composed from the first step's input:
  those that walk the graph (tested only), and those with no laws over
  their inputs, each with why; and the routes the routing leaves open."
  [e]
  (when (and (:behaviour-graph e) (entry-type e))
    (let [ctx (law-ctx e)]
      (vec (concat
             (for [[i [step]] (map-indexed vector (:behaviour-graph e))
                   :when (not (nested? step))
                   :let [r (reach-of ctx i step)]
                   :when (or (:walk r) (:none r))]
               (if (:walk r)
                 (str "step `" step "`: " (:walk r) ", so its laws walk the graph from :in and are only tested")
                 (str "step `" step "`: " (:none r) ", so it has no laws over what reaches it; an ann of its input gives it some")))
             (for [[i [step edges]] (map-indexed vector (:behaviour-graph e))
                   :let [r (reach-of ctx i step)
                         [closure] (when-not (:none r) (step-props nil ctx step r 1))]
                   note (:notes (step-law-laws nil ctx 1 step edges r closure))]
               note)
             (for [{:keys [path why]} (:open (:routing ctx))]
               (str "`" (:fn (:routing ctx)) "` takes a path whose route writ cannot check, " why ": "
                    (routing/show path))))))))

(defn- route-laws
  "The laws the routing leaves to them (writ.spec.routing): for every
  input of the driver that takes the path, the step's result there is
  not in the outcome whose edge the path does not take."
  [{:keys [e gname preds routing]}]
  (let [d (:fn routing)
        [param :as ps] (when d (returns/params-of (returns/target-defns (:target e)) d))
        by-step (group-by :from (:laws routing))]
    (when (= 1 (count ps))
      (for [[step ls] (sort-by (comp str key) by-step)
            [k {:keys [outcome to path call]}] (map-indexed vector ls)
            :let [is-o (if-let [p (get-in preds [step outcome])] (pred-fn-form p call) (tag-test [outcome] call))
                  f (as-law-form (list 'if (cons 'and (:conds path)) (list 'not is-o) true))]
            :when f]
        {:name (symbol (str gname ":" step "#route" (when (next ls) (str "." (inc k)))))
         :oid (str "behaviour." gname "." step ".route" (when (next ls) (str "." (inc k))))
         :prop (list 'forall ['in (entry-type e)]
                     (list 'let [param 'in] f))
         :explain (str "`" d "` sends " step "'s result to " (if (symbol? to) (str "`" to "`") to)
                       " on this path, so it must not be in " outcome
                       ", whose edge goes elsewhere: " (routing/show path))}))))

(defn depth-of
  "The most steps a walked run of behaviour spec e takes: the check's
  :depth, else the spec's, else default-depth."
  [e opts]
  (or (:depth opts) (:depth e) default-depth))

(defn behaviour-laws
  "The laws of behaviour spec e's graph: per fn step, `g:step`, that every
  input reaching it gives one of its outcomes, and per edge, `g:step:o`,
  that some input gives o; a step read by predicates also `g:step#cases`,
  that no two of them hold at once; and `g:step#route`, the routes the
  routing code leaves to laws.  The first step's inputs are :in; a later
  step's are its ann's parameter type when it has one, else the values
  its upstream edges carry, composed from :in (`reach`); a step a loop or
  a nested spec leads to walks runs from :in, each at most (depth-of e
  opts) steps.  The step laws, `g:step[:o]:ensures`, `:when`, `:changes`
  and `g:step:at`, range over the same inputs (step-law-laws)."
  ([spec-ns e] (behaviour-laws spec-ns e {}))
  ([spec-ns e opts]
   (when (and (:behaviour-graph e) (entry-type e))
     (let [ctx (law-ctx e)
           depth (depth-of e opts)]
       (vec (concat
              (for [[_ [step] :as entry] (map-indexed vector (:behaviour-graph e))
                    law (if (nested? step)
                          (:laws (nested-laws spec-ns ctx depth entry))
                          (step-laws spec-ns ctx depth entry))]
                law)
              (route-laws ctx)))))))

;; --- what check reads of the code, for check and for the plan ------------------------

(defn code-reading
  "What a check reads of behaviour spec e's code, given the names of the
  target's defns: {:errors [msg]} for what is wrong with the graph, the
  outcomes its steps return or the routing between them, in that order,
  each stopping the next; else {:errors [] :open [..] :routing r}, :open
  the steps whose outcomes the code does not show (outcome-reading)."
  [e defn-names]
  (let [errs (seq (graph-errors e defn-names))
        defns (when (and (not errs) (:behaviour-graph e)) (returns/target-defns (:target e)))
        reading (when defns (outcome-reading e defns (refines-of e)))
        routed (when (and defns (empty? (:errors reading))) (routing e defns))]
    (cond errs {:errors (vec errs)}
          (seq (:errors reading)) {:errors (vec (:errors reading))}
          (seq (:errors routed)) {:errors (vec (:errors routed))}
          :else {:errors [] :open (vec (:open reading)) :routing routed :defns defns})))

;; --- the plan: the graph described, from what check reads ----------------------------

(defn- law-step-prefix [gname step] (str gname ":" step))

(defn- outcomes-shown [os]
  (let [os (map str os)]
    (case (count os)
      0 "none"
      1 (first os)
      (str (str/join ", " (butlast os)) " and " (last os)))))

(defn- either [os]
  (let [os (map str os)]
    (if (next os) (str (str/join ", " (butlast os)) " or " (last os)) (first os))))

(defn- pred-shown
  "Predicate p as the plan shows it: a fn form's body, or a fn's name."
  [p]
  (pr-str (if (and (seq? p) (contains? '#{fn fn*} (first p))) (nth p 2) p)))

(defn- step-reading
  "How step's outcomes are read, as a phrase: by its spec's :out, the
  `outcomes` predicates, types, or the tags its code returns."
  [e defns refs step edges]
  (let [given (get (outcomes-given e) step)
        states (filter symbol? (keys edges))]
    (cond
      (nested? step)
      (str "its spec's :out, " (outcomes-shown (sort (keys (:out (second (spec-of step)))))))
      (seq states)
      (str "types, "
           (outcomes-shown (for [o (keys edges)]
                             (if-let [r (get refs o)]
                               (str o ", a " (pr-str (:base r)) " where " (pr-str (:pred r)))
                               (str o " " (pred-shown (get given o)))))))
      given
      (str "`outcomes` predicates, "
           (outcomes-shown (for [[o p] (sort-by (comp str key) given)] (str o " " (pred-shown p)))))
      (nil? defns) "the tags its code returns"
      :else
      (let [ps (returns/step-returns (:target e) step defns {:steps (step-fns e)})
            tags (sort-by str (distinct (keep #(tagged-as (keys edges) (:tag %)) ps)))
            called (set (keep :call ps))
            by-call (for [[o t] (sort-by (comp str key) edges)
                          :when (and (contains? called t) (not (some #{o} tags)))]
                      (str o " by its call of `" t "`"))
            open (filter :open ps)]
        (cond
          (empty? ps) "the tags its code returns, but writ cannot read its code"
          (and (seq open) (empty? tags) (empty? by-call))
          "computed, not read from the code, so its laws test them"
          :else
          (str "the tags its code returns, " (outcomes-shown (concat (map str tags) by-call))
               (when (seq open) "; some paths compute the tag, and the laws test those")))))))

(defn- law-about
  "What law l of step says, in a few words, from its name: its suffix
  after the step's prefix, and the step law items, by name."
  [ctx step edges items l]
  (let [{:keys [gname routing]} ctx
        nm (str (:name l))
        suffix (subs nm (count (law-step-prefix gname step)))
        it (get items nm)
        outs (sort-by str (keys edges))
        on #(when % (str "on " % ", "))]
    (cond
      (and it (= :ensures (:kind it)))
      (str (on (:outcome it)) "ensures " (pred-shown (:pred it)))
      (and it (= :when (:kind it))) (str "gives " (:outcome it) " only when " (pred-shown (:pred it)))
      (and it (= :changes (:kind it))) (str (on (:outcome it)) "changes only " (str/join ", " (map pr-str (:pred it))))
      (and it (= :at (:kind it))) (str "at it, " (str/join " and " (map pred-shown (:preds it))))
      (:guard-law l)
      (str "on :" (second (re-find #"^:(.*):ensures$" suffix)) ", ensures "
           (pred-shown (:pred (some #(when (= :ensures (:kind %)) %) (vals items))))
           ", against its interface alone")
      (= "" suffix)
      (if (chained? ctx step)
        (str "every run from it ends in one of the outcomes it leads to, " (either (run-outcomes ctx step)))
        (str "every result is in " (if (next outs) "one of its outcomes, " "its outcome, ") (either outs)))
      (str/starts-with? suffix "#cases") "no two of its predicates hold of one result"
      (str/starts-with? suffix "#route")
      (let [{:keys [outcome to]} (nth (filter #(= step (:from %)) (:laws routing))
                                      (if-let [[_ k] (re-find #"#route\.(\d+)" suffix)] (dec (parse-long k)) 0))]
        (str "where `" (:fn routing) "` sends " step "'s result to " (if (symbol? to) (str "`" to "`") to)
             ", it is not in " outcome ", over `" (:fn routing) "`'s input"))
      (str/ends-with? suffix "#same")
      (str "what takes :" (second (re-find #"^:(.*)#same$" suffix)) " is passed on unchanged")
      (str/starts-with? suffix ":")
      (str "some input gives " (or (some #(when (= suffix (str ":" (name %))) (str %)) outs) suffix))
      :else (:explain l))))

(defn- reach-shown
  "How step's laws range over what reaches it, r (reach-of), a phrase."
  [e depth i step r]
  (cond
    (:none r) (str "no laws over what reaches it: " (:none r) "; an ann of its input gives it some")
    (:walk r) (str "laws walk runs from :in through the real fns, as " (:walk r)
                   ", so they are only tested; a run cut off at :depth " depth " is inconclusive, which fails")
    (zero? i) "laws over :in, composed, so they may be proved"
    (= 1 (count (:params (get (:anns e) step))))
    (str "laws over its ann's type, " (pr-str (:type r)) ", so they may be proved")
    :else (let [ps (:paths r)
                ups (distinct (map (comp :from last) ps))]
            (str "laws over what " (outcomes-shown ups) (if (next ups) " pass" " passes") " on, composed from :in ("
                 (count ps) (if (next ps) " paths" " path") "), so they may be proved"))))

(defn- graph-loops
  "The loops of e's graph, each [cycle passes?]: passes? when every edge
  on it passes on its input unchanged."
  [{:keys [e] :as ctx}]
  (let [es (for [[s edges] (:behaviour-graph e), [o t] edges :when (symbol? t)] [s o t])
        cycles (distinct (keep #(find-cycle es %) (map first (:behaviour-graph e))))
        cycles (vals (into {} (map (fn [c] [(set c) c]) cycles)))]
    (for [c cycles
          :let [hops (map vector c (rest c))
                passes? (and ctx (:defns ctx)
                             (every? (fn [[a b]] (some (fn [[s o t]] (and (= s a) (= t b) (not (nested? a))
                                                                          (passes-on? ctx a o)))
                                                       es))
                                     hops))]]
      [c (boolean passes?)])))

(defn describe
  "Behaviour spec e of spec-ns as the plan shows it, from what check
  reads (code-reading, behaviour-laws, reach-of) and runs nothing:
  {:gname :in :out :depth :errors [msg] :no-code? :steps [{:step :nested?
  :edges :outcomes :reach :laws [{:name :about}] :notes}] :routing {..}
  :graph-loops [[cycle passes?]] :code-loops [[fn bound]]}."
  [spec-ns e]
  (let [refs (refines-of e)
        defn-names (try (set (keys (returns/target-defns (:target e)))) (catch Throwable _ nil))
        cr (if defn-names (code-reading e defn-names) {:errors (spec-errors e refs)})
        ok? (and defn-names (empty? (:errors cr)) (entry-type e))
        ctx (when ok? (law-ctx e (:defns cr) (:routing cr)))
        depth (depth-of e {})
        gname (graph-name e)
        sls (set (map :step (:behaviour-step-laws e)))
        steps (vec (for [[i [step edges]] (map-indexed vector (:behaviour-graph e))
                         :let [items (into {} (map (juxt :name identity)) (step-law-items e gname step))
                               r (when ctx (reach-of ctx i step))
                               laws (when ctx
                                      (concat (if (nested? step)
                                                (:laws (nested-laws spec-ns ctx depth [i [step edges]]))
                                                (step-laws spec-ns ctx depth [i [step edges]]))
                                              (filter #(str/starts-with? (str (:name %)) (str gname ":" step "#route"))
                                                      (route-laws ctx))))
                               notes (when (and ctx (not (:none r)))
                                       (let [[closure] (step-props nil ctx step r 1)]
                                         (:notes (step-law-laws nil ctx 1 step edges r closure))))]]
                     {:step step :i i :nested? (nested? step) :edges edges
                      :outcomes (step-reading e (:defns cr) refs step edges)
                      :reach (when r (reach-shown e depth i step r))
                      :laws (vec (for [l laws] {:name (:name l) :about (law-about ctx step edges items l)}))
                      :notes (vec notes)
                      :step-laws? (contains? sls step)}))
        routing (:routing cr)
        loop-fns (when ctx (distinct (concat (when (= :driver (:kind routing)) [(:fn routing)])
                                             (sort (step-fns e)))))]
    {:gname gname :doc (:doc e) :in (:in e) :out (:out e) :depth depth
     :errors (vec (:errors cr)) :no-code? (nil? defn-names)
     :steps steps
     :routing (when routing
                (assoc (select-keys routing [:kind :fn :open])
                       :named-by (when (= :driver (:kind routing))
                                   (if (:entry e) :entry :name))
                       :calls (sort (distinct (for [{:keys [from to by how]} (:transitions routing)
                                                    :when (and (= :call how) (= from by))]
                                                [from to])))
                       :route-laws (vec (map :name (route-laws ctx)))))
     :graph-loops (graph-loops (or ctx {:e e}))
     :code-loops (vec (for [f loop-fns
                            :let [b (returns/loop-bound (:target e) f (:defns ctx))]
                            :when b]
                        [f b]))}))

;; --- the graph drawn ------------------------------------------------------------------

(defn- diagram-id [prefix x]
  (let [id (str prefix (str/replace (if (keyword? x) (str "out_" (name x)) (str x)) #"[^A-Za-z0-9_]" "_"))]
    (if (contains? #{"end" "state" "note"} id) (str id "_") id)))

(defn- diagram-lines
  "The lines of behaviour spec e's graph as a stateDiagram-v2 body, ids
  prefixed by prefix, indented by pad: each step a state, a nested spec
  a composite state holding its own graph, each :out outcome a final
  state.  seen holds the targets drawn around it."
  [e prefix pad seen]
  (let [id #(diagram-id prefix %)
        graph (:behaviour-graph e)
        line #(str "\n" pad %)]
    (str (line (str "[*] --> " (id (ffirst graph))))
         (apply str (for [[step] graph]
                      (let [[_ ie] (when (and (nested? step) (not (contains? seen step))) (spec-of step))]
                        (if ie
                          (str (line (str "state \"" step "\" as " (id step) " {"))
                               (diagram-lines ie (str (id step) "__") (str pad "  ") (conj seen (:target e)))
                               (line "}"))
                          (line (str "state \"" step "\" as " (id step)))))))
         (apply str (for [o (keys (:out e))] (line (str "state \"" o "\" as " (id o)))))
         (apply str (for [[step edges] graph, [o t] edges]
                      (line (str (id step) " --> " (id t) " : " (if (keyword? o) (name o) (str o))))))
         (apply str (for [o (keys (:out e))] (line (str (id o) " --> [*]")))))))

(defn diagram
  "Behaviour spec e's graph as a mermaid stateDiagram-v2: each step a
  state, each edge labelled with its outcome, each :out outcome a final
  state, and a nested spec a composite state holding its graph."
  [e]
  (str "stateDiagram-v2" (diagram-lines e "" "  " #{(:target e)})))
