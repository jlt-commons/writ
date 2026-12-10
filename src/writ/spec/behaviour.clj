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
            [writ.spec.surface :refer [fail! registry simple-sym?]]
            [writ.spec.calls :refer [find-cycle reachable]]))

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
    (fail! where " :out takes a map of outcome keywords to shapes, had " (pr-str (:out opts)))))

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
    (when-not (keyword? o)
      (fail! "`graph`: `" step "` names an outcome by a keyword, had " (pr-str o)))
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

;; --- running the graph ------------------------------------------------------------

(defn- ctor-of
  "The data constructor named for outcome o: :NotFound for :not-found."
  [o]
  (keyword (apply str (map str/capitalize (str/split (name o) #"-")))))

(defn outcome-of
  "The outcome among outcomes that result r is tagged with: the head of a
  vector, the outcome itself or the constructor named for it.  nil when r
  is tagged with none of them."
  [outcomes r]
  (when (and (vector? r) (keyword? (first r)))
    (some #(when (or (= (first r) %) (= (first r) (ctor-of %))) %) outcomes)))

(defn value-of
  "The value a tagged result r passes along its edge: what follows the tag,
  nil for nothing, the item for one, a vector of them for more."
  [r]
  (case (count r) 1 nil 2 (second r) (subvec r 1)))

(def ^:private max-visits
  "The steps a walked run may take, so a run round a loop ends."
  100)

(defn- step-fn
  "The fn of step of target, read through its var at each call, so a
  stand-in put in its place is the one run."
  [target step]
  (let [s (symbol (str target) (str step))
        v (do (require target) (find-var s))]
    (fn [x] ((deref v) x))))

(defn- machine-of
  "The machine of spec entry e's graph: {:entry step :steps {step {:edges
  {outcome target} :run f}}}, a nested step's :run its spec's machine.
  seen guards a spec that contains itself."
  [e seen]
  {:entry (ffirst (:behaviour-graph e))
   :steps (into {} (for [[step edges] (:behaviour-graph e)]
                     [step {:edges edges
                            :run (if (nested? step)
                                   (when-let [[_ ie] (when-not (contains? seen step) (spec-of step))]
                                     (machine-of ie (conj seen (:target e))))
                                   (step-fn (:target e) step))}]))})

(declare walk)

(defn- take-step
  "[outcome value] of step st run on x, or nil when its result is in none
  of its outcomes (or a nested spec's run ends in none)."
  [{:keys [run edges]} x]
  (cond (map? run) (:end (walk run x))
        run (let [r (run x)]
              (when-let [o (outcome-of (keys edges) r)] [o (value-of r)]))))

(defn walk
  "A run of machine m from x: {:visits [[step outcome] ...] :end [outcome
  value]}, :end nil when a step's result is in none of its outcomes or the
  run is cut off."
  [{:keys [entry steps]} x]
  (loop [s entry, x x, visits [], n 0]
    (let [st (get steps s)
          [o v] (take-step st x)
          visits (conj visits [s o])
          nxt (when o (get (:edges st) o))]
      (cond (keyword? nxt) {:visits visits :end [nxt v]}
            (and nxt (< n max-visits)) (recur nxt v visits (inc n))
            :else {:visits visits}))))

(defn- visits
  "The visits of a run of spec-ns's graph from x, step s run as f."
  [spec-ns s f x]
  (let [s (symbol s)
        m (-> (machine-of (get @registry (symbol spec-ns)) #{})
              (assoc-in [:steps s :run] f))]
    (:visits (walk m x))))

(defn visits-tagged?
  "In a law: does every visit of step s, run as f, on the run of spec-ns's
  graph from x give one of its outcomes?"
  [spec-ns s f x]
  (let [s (symbol s)]
    (every? (fn [[s' o]] (or (not= s s') (some? o))) (visits spec-ns s f x))))

(defn takes?
  "In a law: does the run of spec-ns's graph from x, step s run as f, take
  s's outcome o?"
  [spec-ns s f o x]
  (boolean (some #(= [(symbol s) o] %) (visits spec-ns s f x))))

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
  "[binders closure-of exists-of] for step: the inputs it ranges over and
  the props, given a test on its result `out`, that every input / some
  input meets it."
  [spec-ns e step entry?]
  (let [ann (get (:anns e) step)]
    (if (or entry? (= 1 (count (:params ann))))
      (let [t (if entry? (entry-type e) (first (:params ann)))
            body #(list 'let ['out (list step 'in)] %)]
        [(fn [test] (list 'forall ['in t] (body test)))
         (fn [test] (list 'exists ['in t] (body test)))])
      (let [t (entry-type e)]
        [(fn [_] (list 'forall ['in t] (list `visits-tagged? (str spec-ns) (str step) step 'in)))
         (fn [o] (list 'exists ['in t] (list `takes? (str spec-ns) (str step) step o 'in)))]))))

(defn- step-laws
  "The laws of fn step: its result is one of its outcomes, and each is given."
  [spec-ns e gname [i [step edges]]]
  (let [[closure exists] (step-props spec-ns e step (zero? i))
        direct? (or (zero? i) (= 1 (count (:params (get (:anns e) step)))))
        outs (sort (keys edges))
        base (str gname ":" step)]
    (cons {:name (symbol base) :oid (str "behaviour." gname "." step)
           :prop (closure (tagged outs))
           :explain (str "every input that reaches " step " must give one of its outcomes, "
                         (str/join " or " outs) ", as [outcome value]")}
          (for [o outs]
            {:name (symbol (str base ":" (name o))) :oid (str "behaviour." gname "." step "." (name o))
             :prop (exists (if direct? (tagged [o]) o))
             :explain (str "the graph says " step " can give " o ", but no generated input makes it")}))))

(defn behaviour-laws
  "The laws of behaviour spec e's graph: per fn step, `g:step`, that every
  input reaching it gives one of its outcomes, and per edge, `g:step:o`,
  that some input gives o.  The first step's inputs are :in; a later
  step's are its ann's parameter type when it has one, else the values
  runs from :in carry to it."
  [spec-ns e]
  (when (and (:behaviour-graph e) (entry-type e))
    (let [gname (graph-name e)]
      (vec (for [[_ [step] :as entry] (map-indexed vector (:behaviour-graph e))
                 :when (not (nested? step))
                 law (step-laws spec-ns e gname entry)]
             law)))))
