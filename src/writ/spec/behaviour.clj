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
  targets, soundness, nesting) and makes its laws: per step, that its
  result is one of its outcomes; per edge, that some input takes it."
  (:require [clojure.string :as str]
            [writ.arity :as arity]
            [writ.spec.surface :refer [fail! registry simple-sym? subst-var]]
            [writ.spec.calls :refer [find-cycle reachable]]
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
                 (input-errors e)))))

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
  "[outcome r] of result r, the one outcome whose predicate holds; nil
  when none or several do."
  [preds r]
  (let [os (for [[o p] preds :when (try (p r) (catch Throwable _ false))] o)]
    (when (= 1 (count os)) [(first os) r])))

(defn- take-step
  "[outcome value] of step st run on x, nil when its result is in none of
  its outcomes, or {:cut-off step} when a nested spec's run was cut off."
  [{:keys [run edges preds]} x depth]
  (cond (map? run) (let [w (walk run x depth)] (if (:cut-off w) (select-keys w [:cut-off]) (:end w)))
        preds (by-preds preds (run x))
        run (let [r (run x)]
              (when-let [o (outcome-of (keys edges) r)] [o (value-of r)]))))

(defn walk
  "A run of machine m from x of at most depth steps: {:visits [[step
  outcome] ...] :end [outcome value]}, :end nil when a step's result is in
  none of its outcomes, and :cut-off, the step the run was at, when it
  took depth steps and reached no outcome of the spec."
  ([m x] (walk m x default-depth))
  ([{:keys [entry steps]} x depth]
   (loop [s entry, x x, visits []]
     (let [st (get steps s)
           r (take-step st x depth)]
       (if (map? r)
         {:visits visits :cut-off (:cut-off r)}
         (let [[o v] r
               visits (conj visits [s o])
               nxt (when o (get (:edges st) o))]
           (cond (keyword? nxt) {:visits visits :end [nxt v]}
                 (nil? nxt) {:visits visits}
                 (< (count visits) depth) (recur nxt v visits)
                 :else {:visits visits :cut-off nxt})))))))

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
        m (-> (machine-of (symbol spec-ns) (get @registry (symbol spec-ns)) #{})
              (assoc-in [:steps s :run] f))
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

(defn- tagged
  "The test that out is tagged with one of outcomes."
  [outcomes]
  (list 'and '(vector? out)
        (list (quote contains?) (set (mapcat (juxt identity ctor-of) outcomes)) (quote (first out)))))

(defn- step-props
  "[closure-of exists-of] for step: given a test on its result `out`, the
  props that every input reaching it / some input meets it.  The walk's
  props take the outcome itself, not a test."
  [spec-ns e [i step] direct? depth]
  (if direct?
    (let [t (if (zero? i) (entry-type e) (first (:params (get (:anns e) step))))
          body #(list 'let ['out (list step 'in)] %)]
      [(fn [test] (list 'forall ['in t] (body test)))
       (fn [test] (list 'exists ['in t] (body test)))])
    (let [t (entry-type e)]
      [(fn [_] (list 'forall ['in t] (list `visits-tagged? (str spec-ns) (str step) step 'in depth)))
       (fn [o] (list 'exists ['in t] (list `takes? (str spec-ns) (str step) step o 'in depth)))])))

(defn- direct?
  "Are step's laws over its own inputs: the first step's, or a step with
  an ann of one parameter?"
  [e i step]
  (or (zero? i) (= 1 (count (:params (get (:anns e) step))))))

(defn- pred-laws
  "The laws of a step read by predicates preds: one of them holds of
  every result, no two at once, and each of some."
  [{:keys [base oid closure exists direct?]} step preds]
  (let [outs (sort-by str (keys preds))
        test-of #(pred-fn-form (get preds %) 'out)
        pairs (for [[i a] (map-indexed vector outs), b (drop (inc i) outs)] [a b])]
    (concat
      [{:name (symbol base) :oid oid
        :prop (closure (cons 'or (map test-of outs)))
        :explain (str "every result of " step " must be in one of its outcomes, "
                      (str/join " or " outs) ", by their predicates")}]
      (when direct?
        (for [[k [a b]] (map-indexed vector pairs)]
          {:name (symbol (str base "#cases" (when (next pairs) (str "." (inc k)))))
           :oid (str oid ".cases" (when (next pairs) (str "." (inc k))))
           :prop (closure (list 'not (list 'and (test-of a) (test-of b))))
           :explain (str "the predicates of " a " and " b " both hold of a result of " step
                         ": a result is in one outcome")}))
      (for [o outs]
        {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o))
         :prop (exists (if direct? (test-of o) o))
         :explain (str "the graph says " step " can give " o ", but no generated input makes it")}))))

(defn- step-laws
  "The laws of fn step: its result is one of its outcomes, and each is given."
  [spec-ns e gname preds depth [i [step edges]]]
  (let [direct? (direct? e i step)
        [closure exists] (step-props spec-ns e [i step] direct? depth)
        outs (sort-by str (keys edges))
        base (str gname ":" step)
        oid (str "behaviour." gname "." step)]
    (if-let [ps (get preds step)]
      (pred-laws {:base base :oid oid :closure closure :exists exists :direct? direct?} step ps)
      (cons {:name (symbol base) :oid oid
             :prop (closure (tagged outs))
             :explain (str "every input that reaches " step " must give one of its outcomes, "
                           (str/join " or " outs) ", as [outcome value]")}
            (for [o outs]
              {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o))
               :prop (exists (if direct? (tagged [o]) o))
               :explain (str "the graph says " step " can give " o ", but no generated input makes it")})))))

(defn depth-of
  "The most steps a walked run of behaviour spec e takes: the check's
  :depth, else the spec's, else default-depth."
  [e opts]
  (or (:depth opts) (:depth e) default-depth))

(defn behaviour-laws
  "The laws of behaviour spec e's graph: per fn step, `g:step`, that every
  input reaching it gives one of its outcomes, and per edge, `g:step:o`,
  that some input gives o; a step read by predicates also `g:step#cases`,
  that no two of them hold at once.  The first step's inputs are :in; a
  later step's are its ann's parameter type when it has one, else the
  values runs from :in carry to it, each run at most (depth-of e opts)
  steps."
  ([spec-ns e] (behaviour-laws spec-ns e {}))
  ([spec-ns e opts]
   (when (and (:behaviour-graph e) (entry-type e))
     (let [gname (graph-name e)
           preds (predicates e (refines-of e))
           depth (depth-of e opts)]
       (vec (for [[_ [step] :as entry] (map-indexed vector (:behaviour-graph e))
                  :when (not (nested? step))
                  law (step-laws spec-ns e gname preds depth entry)]
              law))))))
