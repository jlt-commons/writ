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

  writ.spec.behaviour-graph parses the form and runs its static checks
  (binding, targets, soundness, nesting).  This namespace reads the routing between the steps from
  the code (writ.spec.routing) and makes its laws: per step, that its
  result is one of its outcomes, over what reaches it; per edge, that some
  input takes it; per route the code decides by data, that it is the
  graph's; and the step laws the spec gives with `ensures`, `when`,
  `changes` and `at`, over what reaches the step."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.spec.behaviour-graph :refer [ctor-of graph-name nested? outcomes-form-errors outs-of
                                                pattern-analysis pattern-errors pattern-names pred-fn-form predicates
                                                shape-errors spec-of state-errors step-fns tagged-as]
             :as bgraph]
            [writ.spec.behaviour-join :as bjoin]
            [writ.spec.behaviour-route :refer [as-law-form defns-of entry-type passes-laws route-laws tag-test]]
            [writ.spec.behaviour-run :as brun :refer [default-depth]]
            [writ.spec.behaviour-explain :refer [guard-clauses step-law-explain]]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.behaviour-env :as benv]
            [writ.spec.surface :refer [guard-of]]
            [writ.spec.calls :refer [find-cycle reachable]]
            [writ.spec.env-graph :as env]
            [writ.spec.graph :refer [frame-test]]
            [writ.spec.interface :as iface]
            [writ.spec.returns :as returns]
            [writ.spec.routing :as routing]
            [writ.spec.static :refer [refines-of]]
            [writ.spec.temporal :as temporal]))

;; --- outcomes: read from the code, or given by predicates ----------------------------

(defn- called-by
  "The steps return paths ps call; a step that starts steps at once, by
  edges, calls them anywhere on a path."
  [edges ps]
  (into (set (keep :call ps))
        (when (some bgraph/fork? (vals edges))
          (for [p ps, f (cons (:closed p) (:conds p))
                x (tree-seq coll? seq f)
                :when (and (seq? x) (symbol? (first x)))]
            (symbol (name (first x)))))))

(defn- read-step
  "What the return paths ps of step, with edges, say: :errors, and :open,
  the paths the code does not show.  An outcome whose edge goes to a step
  the code calls is given by that call.  joined are the outcomes of the
  joins whose steps step starts: where the steps call each other, its
  code may give them, ending the join (writ.spec.routing checks it gives
  them where the join does)."
  [step edges ps joined]
  (let [outs (keys edges)
        called (called-by edges ps)
        tagged (filter :tag ps)
        plain (filter :plain ps)
        open (filter :open ps)
        tag-eg (or (some #(when (keyword? %) %) (sort-by str outs)) :ok)
        fix (str "tag its returns, [" tag-eg " value], or give its outcomes, (outcomes " step " {" tag-eg " pred, ...})")]
    {:open (vec open)
     :errors (concat
               (for [[t [p]] (sort-by (comp str key) (group-by :tag tagged))
                     :when (not (tagged-as outs t))
                     :when (not (tagged-as joined t))]
                 (str "step `" step "` can return " t ", which has no edge: " (returns/show-path p)))
               (cond
                 (and (empty? tagged) (empty? called) (empty? open) (seq plain))
                 [(str "step `" step "` returns no tagged value, as " (returns/show-path (first plain)) ": " fix)]
                 (seq plain)
                 [(str "step `" step "` returns a value tagged with no outcome, " (returns/show-path (first plain))
                       ": " fix)])
               (when (and (empty? open) (seq tagged))
                 (for [o (sort-by str outs)
                       :when (not-any? called (bgraph/targets (get edges o)))
                       :when (not-any? #(= o (tagged-as outs (:tag %))) tagged)]
                   (str "step `" step "` maps " o ", but no return path of its code gives it"))))}))

(defn- joined-outcomes
  "The outcomes of the joins whose steps step of e starts."
  [e step]
  (let [graph (into {} (:behaviour-graph e))]
    (vec (distinct (for [j (keys (:behaviour-joins e))
                         :when (= step (:from (bgraph/fork-of e j)))
                         o (keys (get graph j))]
                     o)))))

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
                     :when (and (not (nested? step)) (not (contains? pred-steps step))
                                (not (env/wait-step? e step)))
                     :let [ps (returns/step-returns (:target e) step defns {:steps (step-fns e)})]
                     :when ps]
                 (assoc (read-step step edges ps (joined-outcomes e step)) :step step :read (set (keep :tag ps))))]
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
    (vec (concat (shape-errors e)
                 (outcomes-form-errors e)
                 (state-errors e refs)
                 (pattern-errors e)))))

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
     :ctor-of ctor-of :gname (graph-name e) :entry (:entry e)
     :joins (:behaviour-joins e) :combined (fn [j os] (bgraph/combined e j os))
     :passes (bgraph/passes-of e)
     ;; join -> the step whose edge starts the steps it joins
     :join-forks (into {} (for [j (keys (:behaviour-joins e)) :let [f (bgraph/fork-of e j)] :when f] [j (:from f)]))}))

(defn- nested-entry
  "The fn, qualified, that runs nested step as one call: its spec's
  driver (or the fn that runs it through writ.run), or its first step
  where its steps call each other; nil where
  its code does not route it (a caller does)."
  [step]
  (when-let [[_ ie] (spec-of step)]
    (try
      (let [r (routing/find-routing (graph-info ie (defns-of ie)))]
        (case (:kind r)
          (:driver :graph) (symbol (str (:target ie)) (str (:fn r)))
          :steps (symbol (str (:target ie)) (str (ffirst (:behaviour-graph ie))))
          nil))
      (catch Throwable _ nil))))

(defn- with-nested-calls
  "defns, e's target's, with each call of a nested step's entry fn
  (nested-entry), by a qualified name, read as a call of the step: the
  routing reads it as it reads a call of a fn step."
  [e defns]
  (let [entries (into {} (for [[s] (:behaviour-graph e)
                               :when (nested? s)
                               :let [f (nested-entry s)]
                               :when f]
                           [f s]))
        fq (fn [sym]
             (let [v (try (ns-resolve (:target e) sym) (catch Throwable _ nil))
                   m (when (var? v) (meta v))]
               (when m (symbol (str (ns-name (:ns m))) (str (:name m))))))]
    (if (empty? entries)
      defns
      (walk/postwalk (fn [x]
                       (if (and (map? x) (= :ref (:op x)) (symbol? (:name x)) (namespace (:name x)))
                         ;; shown as the code writes the call (returns/readable)
                         (if-let [s (get entries (fq (:name x)))]
                           (assoc x :name (with-meta s {:writ/called (:name x)}))
                           x)
                         x))
                     defns))))

(defn routing
  "Where behaviour spec e's graph is routed in its code, the transitions
  the code makes and what is wrong with them (writ.spec.routing/extract).
  defns are the target's lowered defns (writ.spec.returns/target-defns).
  A nested step is a step the routing calls too, by the fn that runs it
  (nested-entry)."
  ([e] (routing e (defns-of e)))
  ([e defns]
   (routing/extract (update (graph-info e (with-nested-calls e defns)) :steps
                            into (filter nested? (map first (:behaviour-graph e)))))))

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

(defn outcome-hop
  "The hop along edge (from, o) when from's result is its outcome: run
  it, test the result for o, pass on its value, or what `passes` makes
  of it."
  [{:keys [preds pairs e]} from o]
  (let [pass #(bgraph/passing e from o %)]
    (if-let [p (get-in preds [from o])]
      {:from from :o o :run (fn [r] (pred-fn-form p r)) :value pass}
      {:from from :o o :run (fn [r] (tag-test [o] r)) :value (fn [r] (pass (value-form (get pairs from) r)))})))

(defn- show-closed [p] (routing/show p))

(defn code-hops
  "The hops from step `from` to step `to` that the steps' own code makes:
  one per call path, its tests and the argument it passes, closed over
  from's parameter.  With `by`, the hops of from, a join, that step by
  makes in its own code, where it starts the steps the join waits for
  and calls the step after it."
  ([ctx from to] (code-hops ctx from to from))
  ([{:keys [routing defns]} from to by]
  (let [[param :as ps] (returns/params-of defns by)]
    (when (= 1 (count ps))
      (for [{:keys [path call] f :from t :to how :how b :by} (:transitions routing)
            :when (and (= from f) (= by b) (= to t) (= :call how))
            :let [c (or call (first (filter #(= to (returns/step-of %))
                                            (returns/step-calls {:steps #{to}} (:closed path)))))]
            :when c
            :let [h (as-law-form [(vec (:conds path)) (second c)])]]
        (if h
          {:from by :param param :conds (first h) :arg (second h)}
          {:from by :unstated (str "the code that calls it reads what a law cannot name: " (show-closed path))}))))))

(defn chained?
  "Does step call others in its own code, so its result is not its
  outcome?"
  [{:keys [routing]} step]
  (boolean (some #(and (= step (:from %) (:by %)) (= :call (:how %))) (:transitions routing))))

(defn- any-chained?
  "Does some step call others in its own code?"
  [{:keys [routing]}]
  (boolean (some #(and (= (:from %) (:by %)) (= :call (:how %))) (:transitions routing))))

(declare apply-pred inner-shape)

(defn- root-name
  "The short name of nested step, for the names a law gives the values
  its interface stands for: its target's last part."
  [step]
  (last (str/split (name step) #"\.")))

(defn- nested-root
  "The first hop of a path that starts where nested step gives outcome
  o: what it passes on is any value of the shape its interface gives o
  (inner-shape), named :var, which, where this spec has an ensures of
  that outcome, also meets it (:hyp) for some value of its :in (:in-var);
  its interface's promise of that ensures is a law (interface-laws).
  The steps after a nested spec rely on its interface alone, never on
  its code."
  [{:keys [e]} step o]
  (let [base (str (root-name step) "__" (name o))
        v (symbol base)
        in (symbol (str base "__in"))
        ens (first (for [{:keys [kind all by] st :step} (:behaviour-step-laws e)
                         :when (and (= st step) (= :ensures kind))
                         :let [p (if by (get by o) all)]
                         :when p]
                     p))]
    (cond-> {:from step :root :nested :outcome o :var v :type (inner-shape step o)}
      ens (assoc :in-var in :in-type (entry-type (second (spec-of step)))
                 :hyp (apply-pred ens [in v] 2)))))

(declare join-hops)

(defn- hops-into
  "The hops that arrive at step: one per upstream edge, or per call path
  of an upstream step that calls it; from a nested spec, the root of the
  paths through it (nested-root); from a join, one per way through the
  branches the steps it joins are on (join-hops)."
  [{:keys [e] :as ctx} step]
  (for [[from edges] (:behaviour-graph e)
        [o t] (sort-by (comp str key) edges)
        :when (some #{step} (bgraph/targets t))
        :let [fork (when (bgraph/join-step? from) (:from (bgraph/fork-of e from)))]
        h (cond (and fork (chained? ctx fork)) (distinct (code-hops ctx from step fork))
                (bgraph/join-step? from) (map #(assoc % :to step) (join-hops ctx from o))
                (nested? from) [(assoc (nested-root ctx from o) :to step)]
                (chained? ctx from) (distinct (code-hops ctx from step))
                :else [(assoc (outcome-hop ctx from o) :to step)])]
    h))

;; --- through a join (writ.spec.behaviour-join) ----------------------------------------

(defn join-hops
  "The hops through join j that give outcome o: one per choice of a path
  along each branch (branch-paths), each {:from j :o o :join true
  :fork-from s :fork-hop h :branches [[path step] ..] :test :value}."
  [{:keys [e] :as ctx} j o]
  (when-let [{:keys [from branches] fo :o} (bgraph/fork-of e j)]
    (let [hop #(outcome-hop ctx %1 %2)
          {:keys [test value]} (bjoin/join-outcome e hop j o)
          per (for [[b m] branches] (map #(vector % m) (bjoin/branch-paths e hop b m max-paths)))
          combos (reduce (fn [acc xs] (for [c acc, x xs] (conj c x))) [[]] per)]
      (for [c (take (inc max-paths) combos)]
        {:from j :o o :join true :fork-from from :fork-hop (outcome-hop ctx from fo)
         :branches c :test test :value value}))))

(defn passes-on?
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
         (not (contains? (bgraph/passes-of e) [step o]))
         ;; a step that updates the spec's vars changes the state going round, if not its input
         (not (bvars/may-update? ctx step))
         (let [os (filter #(or (= o (:tag %)) (= (:tag %) (ctor-of o)))
                          (returns/step-returns (:target e) step defns {:steps (step-fns e)}))]
           (and (seq os) (every? #(in? (second (:closed %))) os))))))

(defn step-edges
  "The edges of e's graph between steps, as [from outcome to]."
  [e]
  (for [[s edges] (:behaviour-graph e), [o t] edges, t (bgraph/targets t)] [s o t]))

(declare edge-shapes)

(defn carrier
  "The type the inputs of step range over when it is a loop's root: :in
  for the first step, else the parameter of its ann of one, else the
  shape inferred for what reaches it (edge-shapes), when that says more
  than Any; nil for a nested spec."
  [{:keys [e] :as ctx} step]
  (cond (or (nested? step) (bgraph/join-step? step)) nil
        (= step (ffirst (:behaviour-graph e))) (entry-type e)
        (= 1 (count (:params (get (:anns e) step)))) (first (:params (get (:anns e) step)))
        :else (let [t (get-in (if-let [d (:shapes ctx)] @d (edge-shapes ctx)) [:in step])]
                (when-not (iface/any?* t) t))))

(defn- loop-roots*
  "step -> its type, for each step on a loop that may change what it
  passes round whose inputs have a type to range over (carrier).  What
  reaches such a step is any value of its type that meets its `at`, the
  loop's invariant: the steps after it compose from there, and laws show
  the loop keeps the invariant (loop-laws)."
  [{:keys [e] :as ctx}]
  (let [es (step-edges e)
        changing (remove (fn [[a o _]] (and (not (nested? a)) (passes-on? ctx a o))) es)
        on-loop (set (for [[a _ b] changing
                           :when (contains? (reachable es b) a)
                           x (reachable es b)
                           :when (contains? (reachable es x) a)]
                       x))]
    ;; a step an event leads to is sampled, not composed from a root
    (into {} (for [x on-loop :when (not (contains? (benv/env-reached e) x)) :let [t (carrier ctx x)] :when t] [x t]))))

(defn loop-roots
  "loop-roots*, read once a ctx (law-ctx keeps it)."
  [ctx]
  (if-let [d (:loop-roots ctx)] @d (loop-roots* ctx)))

(defn- loop-into
  "A loop among the steps that lead to step that may change what it
  passes round, as a list of steps, or nil.  A loop whose every edge
  passes on its input unchanged (passes-on?) brings the steps on it no
  input that did not reach them by a path that does not go round it,
  and one through a loop root (loop-roots) is cut there: what reaches
  the root is its invariant's."
  [{:keys [e] :as ctx} step]
  (let [roots (loop-roots ctx)
        es (remove (fn [[_ _ b]] (contains? roots b)) (step-edges e))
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
  (let [es (step-edges e)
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

(declare step-law-items)

(defn invariant
  "The preds of the `at` of step, its own and every step's, joined."
  [{:keys [e gname]} step]
  (some #(when (= :at (:kind %)) (:preds %)) (step-law-items e gname step)))

(defn- loop-root
  "The first hop of a path that starts at loop root step: what reaches it
  is any value of its type, named :var, that meets its `at` (:hyp)."
  [ctx step]
  (let [v (symbol (str step "__in"))
        inv (invariant ctx step)
        hyps (map #(apply-pred % [v (bvars/vars-now (:e ctx))] 1) inv)]
    (cond-> {:from step :root :loop :var v :type (get (loop-roots ctx) step)}
      (seq hyps) (assoc :hyp (if (next hyps) (cons 'and hyps) (first hyps))))))

(def ^:private ^:dynamic *rooting*
  "The loop roots whose arrivals are being composed, so composing them
  does not ask again."
  #{})

(declare arrivals)

(defn- paths-into
  "The paths from the first step to step, each a vector of hops, or
  {:walk why} when they are not a finite few.  Only paths that come to
  no step twice: a loop that passes on its input brings nothing more."
  [{:keys [e] :as ctx} step]
  (let [entry (ffirst (:behaviour-graph e))
        roots (loop-roots ctx)]
    (if-let [c (loop-into ctx step)]
      {:walk (str "a loop leads to it, " (str/join " -> " c))}
      (letfn [(into-step [s seen]
                (if (= s entry)
                  [[]]
                  (for [h (hops-into ctx s)
                        :let [up (if (:join h) (:fork-from h) (:from h))
                              lr (get roots up)]
                        :when (or lr (:root h) (not (contains? seen up)))
                        ;; a path through a nested spec starts at its interface,
                        ;; one through a loop's root at its invariant
                        p (cond (:root h) [[]]
                                lr [[(loop-root ctx up)]]
                                :else (into-step up (conj seen up)))]
                    (conj p h))))]
        (let [ps (vec (take (inc max-paths) (into-step step #{step})))
              ;; a loop root stands in for what comes round its loop only where
              ;; what arrives at it is composed too
              open-root (first (for [r (distinct (keep #(when (= :loop (:root (first %))) (:from (first %))) ps))
                                     :when (not (contains? *rooting* r))
                                     :when (not (:paths (binding [*rooting* (conj *rooting* r)] (arrivals ctx r))))]
                                 r))]
          (cond open-root {:walk (str "a loop leads to it through " open-root
                                      ", and what reaches " open-root " is not composed")}
                (some :unstated (apply concat ps)) {:none (:unstated (first (filter :unstated (apply concat ps))))}
                (empty? ps) {:walk "no path from the first step reaches it"}
                (> (count ps) max-paths) {:walk (str "more than " max-paths " paths lead to it")}
                :else {:paths ps}))))))

(declare run-hops)

(defn- guarded
  "test guarding then, in mode :all (if it fails, the law holds) or
  :some (it must pass)."
  [mode test then]
  (if (= :all mode) (list 'if test then true) (list 'and test then)))

(defn- join-run
  "Form running join hop h, the rest after it, from input x: the fork
  step on x, each branch on its value with the step it joins, then the
  join's combined test and value."
  [h more x end mode n]
  (let [{:keys [fork-from fork-hop branches test value]} h
        r (symbol (str "r__" n))
        f (symbol (str "f__" n))
        ms (vec (for [i (range (count branches))] (symbol (str "m__" n "_" i))))
        x' (symbol (str "in__" n))
        then (list 'let [x' (value ms)] (run-hops more x' end mode (inc n)))
        nest (reduce (fn [inner [i [path m]]]
                       (run-hops path f (fn [y] (list 'let [(nth ms i) (list m y)] inner))
                                 mode (+ (* 1000 n) (* 100 (inc i)))))
                     (guarded mode (test ms) then)
                     (reverse (map-indexed vector branches)))]
    (list 'let [r (list fork-from x)]
          (guarded mode ((:run fork-hop) r) (list 'let [f ((:value fork-hop) r)] nest)))))

(defn run-hops
  "Form running hops from input x to (end x'), in mode :all (each path's
  arrival meets end) or :some (one does)."
  [hops x end mode n]
  (if-let [{:keys [from run value param conds arg root var hyp] :as h} (first hops)]
    (cond
      (:join h) (join-run h (rest hops) x end mode n)
      root (let [next* (run-hops (rest hops) var end mode (inc n))]
             (if (nil? hyp) next* (guarded mode hyp next*)))
      :else
      (let [x' (symbol (str "in__" n))
            r (symbol (str "r__" n))
            next* (list 'let [x' (if run (value r) arg)] (run-hops (rest hops) x' end mode (inc n)))]
        (list 'let (if run [r (list from x)] [param x])
              (guarded mode (if run (run r) (cons 'and conds)) next*))))
    (end x)))

(defn- binders-of
  "The binders a law over paths quantifies: :in's, for the paths from
  the first step, and the values each nested spec's interface stands for,
  for those that start at one."
  [e paths]
  (let [roots (distinct (keep #(when (:root (first %)) (first %)) paths))]
    (vec (concat (when (some #(not (:root (first %))) paths) ['in (entry-type e)])
                 (mapcat (fn [r] (concat (when (:in-var r) [(:in-var r) (:in-type r)]) [(:var r) (:type r)]))
                         roots)))))

(defn- relies-of
  "The nested specs whose interfaces the paths of reach r start at."
  [r]
  (set (keep #(when (= :nested (:root (first %))) (:from (first %))) (:paths r))))

(defn- arrivals
  "What reaches loop root step, as paths: :in, for the first step, and
  each path from a root into it, its own invariant's among them, which
  the loop laws range over: the base and the step of an induction round
  the loop."
  [{:keys [e] :as ctx} step]
  (let [entry (ffirst (:behaviour-graph e))
        roots (loop-roots ctx)
        from-root (fn [h] (cond (:root h) [h]
                                (get roots (:from h)) [(loop-root ctx (:from h)) h]))
        ;; the hops into step, each back to a root, else through paths-into's walk
        ups (for [h (hops-into ctx step)]
              (if-let [r (from-root h)]
                {:paths [r]}
                (let [up (paths-into ctx (:from h))]
                  (if (:paths up) {:paths (mapv #(conj % h) (:paths up))} up))))
        ps (vec (concat (when (= step entry) [[]]) (mapcat :paths ups)))]
    (if-let [bad (first (remove :paths ups))]
      bad
      {:paths ps :binders (binders-of e ps) :type (entry-type e)})))

(defn- reach
  "How step's laws range over what reaches it: {:type T} for the first
  step and one with an ann, {:paths [...] :type :in-type} for one whose
  inputs are composed from the first step's, or {:walk why}."
  [ctx i step]
  (let [{:keys [e]} ctx]
    (cond
      ;; an event from outside changes what reaches it: runs are sampled
      (contains? (benv/env-reached e) step)
      {:walk "an event from outside leads to it, so what reaches it is sampled from runs"}
      ;; a loop's root: any value of its type that meets its invariant
      (and (contains? (loop-roots ctx) step)
           (:paths (binding [*rooting* (conj *rooting* step)] (arrivals ctx step))))
      (let [r (loop-root ctx step)]
        {:type (:type r) :paths [[r]] :binders [(:var r) (:type r)] :loop-root step
         :arrivals (binding [*rooting* (conj *rooting* step)] (arrivals ctx step))})
      ;; what comes round a loop to the first step is more than :in
      (and (zero? i) (loop-into ctx step))
      {:walk (str "a loop leads to it, " (str/join " -> " (loop-into ctx step)))}
      (zero? i) {:type (entry-type e) :paths [[]]}
      (= 1 (count (:params (get (:anns e) step)))) {:type (first (:params (get (:anns e) step))) :paths [[]]}
      :else (let [r (paths-into ctx step)]
              (if (or (:walk r) (:none r)) r (assoc r :type (entry-type e) :binders (binders-of e (:paths r))))))))

(defn- agent-hop
  "The first agent var a step before step on reach r's paths reads or sends to, with that
  step: [step agent], or nil.  Its actions may run between that step and this one, which
  composing the steps one after the other leaves out."
  [{:keys [e var-effects]} r]
  (let [ags (set (keys (bvars/agents e)))]
    (when (seq ags)
      (let [fx (if var-effects @var-effects (bvars/step-effects e))]
        (first (for [p (:paths r), h p
                     :let [s (or (:fork-from h) (:from h))]
                     :when (symbol? s)
                     :let [{:keys [reads updates]} (get fx s)
                           a (first (filter #(or (contains? reads %) (contains? updates %)) (sort ags)))]
                     :when a]
                 [s a]))))))

(defn reach-of
  "reach, where a walk of the graph cannot stand in: the steps call each
  other, so a step's result is not its outcome, and a walk would not
  follow them.  Then {:none why}: the step has no laws over its inputs.
  Nor where a step before it on the way touches an agent var: its actions
  may run between the steps, which the composed laws, reading the steps
  one after the other, leave out (the state search, the induction and the
  model check take them as moves)."
  [ctx i step]
  (let [r (reach ctx i step)]
    (cond
      (and (:walk r) (any-chained? ctx)) {:none (:walk r)}
      (agent-hop ctx r) (let [[s a] (agent-hop ctx r)]
                          {:none (str "`" s "`, a step before it, touches agent `" a "`, whose actions may run"
                                      " between the steps; an invariant or model check states that")})
      :else r)))

(defn step-props
  "[closure-of exists-of] for step: given a test on its result `out` (or
  a fn of the arriving input's form to a test), the props that every
  input reaching it / some input meets it.  The walk's props take the
  outcome itself, not a test."
  [spec-ns ctx step {:keys [type paths walk binders]} depth]
  (if walk
    (let [t (entry-type (:e ctx))]
      [(fn [_] (list 'forall ['in t] (list `brun/visits-tagged? (str spec-ns) (str step) step 'in depth)))
       (fn [o] (list 'exists ['in t] (list `brun/takes? (str spec-ns) (str step) step o 'in depth)))])
    (let [end (fn [test] (if (fn? test) test (fn [x] (list 'let ['out (list step x)] test))))
          body (fn [test mode]
                 (let [fs (map #(run-hops % 'in (end test) mode 1) paths)]
                   (if (next fs) (cons (if (= :all mode) 'and 'or) fs) (first fs))))]
      [(fn [test] (list 'forall (or binders ['in type]) (body test :all)))
       (fn [test] (list 'exists (or binders ['in type]) (body test :some)))])))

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

(defn run-outcomes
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
        exits (get-in ctx [:routing :exits step])
        own (set (keep (fn [[s o]] (when (= s step) o)) exits))
        ;; an outcome of a step read by predicates is the result itself
        by-pred (sort-by str (distinct (for [[s o] exits :when (get-in ctx [:preds s o])] [s o])))
        tags (sort-by str (distinct (for [[s o] exits :when (not (get-in ctx [:preds s o]))] o)))
        test (let [ts (concat (when (seq tags) [(tagged tags)])
                              (map (fn [[s o]] (pred-fn-form (get-in ctx [:preds s o]) 'out)) by-pred))]
               (if (next ts) (cons 'or ts) (first ts)))]
    (cons {:name (symbol base) :oid oid
           :prop (closure test)
           :explain (str "every input that reaches " step " must end its run in one of "
                         (str/join " or " outs)
                         (cond (empty? by-pred) ", as [outcome value]"
                               (empty? tags) ", by their predicates"
                               :else (str ", as [outcome value] or, for "
                                          (str/join " and " (distinct (map second by-pred)))
                                          ", by their predicates")))}
          (for [o (sort-by str (keys edges))
                :let [t (path-test ctx step o)
                      ;; an outcome it gives back for another fn to route
                      ;; the run is bound so the law says what the step's code does,
                      ;; though the path's tests may call no fn of the target
                      t (cond t (when (= 1 (count ps)) (fn [x] (list 'let [param x 'run__out (list step x)] t)))
                              (contains? own o) (tagged [o]))]
                :when t]
            {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o))
             :prop (exists t)
             :explain (str "the graph says " step " can give " o ", but no generated input makes its code take it")}))))

;; --- the interface: the shapes of what the edges carry -----------------------------------
;;
;; Each edge carries the value its step passes on.  Its shape is inferred
;; from the step's return paths (writ.spec.interface/type-of), given the
;; shape of what reaches the step, from the first step's input forward
;; and round the graph's loops until nothing changes; a nested spec's
;; edges carry the shapes its interface gives.  An outcome of the spec
;; whose :out leaves its shape out has the shape of every value the edges
;; to it carry.

(declare law-ctx)

(def ^:private max-rounds
  "The rounds of the graph the shapes are carried round before what has
  not settled is taken as Any."
  16)

(defn- path-shape
  "The shape of what return path p passes along its edge, the step's
  parameter having shape env's: the value after the tag, or the result
  itself for a step read by predicates."
  [p env by-preds?]
  (let [c (:closed p)]
    (cond by-preds? (iface/type-of c env)
          (not (vector? c)) 'Any
          (= 1 (count c)) 'Unit
          (= 2 (count c)) (iface/type-of (second c) env)
          :else 'Any)))

(defn- step-values
  "{outcome shape} of what fn step, with edges, passes on along each
  edge, its input of shape in (nil, unknown).  A path the code does not
  show makes every edge's Any."
  [{:keys [e defns preds]} step edges in]
  (let [[param :as ps] (returns/params-of defns step)
        env (if (and (= 1 (count ps)) in) {param in} {})
        paths (returns/step-returns (:target e) step defns {:steps (step-fns e)})
        by-preds? (boolean (get preds step))
        open? (or (empty? paths) (some :open paths))]
    (into {} (for [o (keys edges)
                   :let [own (if by-preds? paths (filter #(= o (tagged-as (keys edges) (:tag %))) paths))
                         t (reduce iface/join nil (map #(path-shape % env by-preds?) own))
                         t (if (or open? (nil? t)) 'Any t)
                         ;; what `passes` makes of the value
                         f (get (bgraph/passes-of e) [step o])]]
               [o (if f (iface/type-of (nth f 2) {(first (second f)) t}) t)]))))

(declare interface-shapes)

(defn inner-shape
  "The shape nested step's interface gives its outcome o: its :out's, or
  the one inferred for it where :out leaves it out."
  [step o]
  (let [[_ ie] (spec-of step)]
    (or (:shape (get (interface-shapes (try (law-ctx ie) (catch Throwable _ {:e ie}))) o)) 'Any)))

(defn carried
  "The shape step `from`, of input shape in, hands step `to` along its
  edge for o: its value v, or where from calls to in its own code, the
  arguments its calls pass."
  [{:keys [defns] :as ctx} from to in v]
  (if (chained? ctx from)
    (let [[param :as ps] (returns/params-of defns from)
          env (if (and (= 1 (count ps)) in) {param in} {})
          hops (distinct (code-hops ctx from to))]
      (if (or (empty? hops) (some :unstated hops))
        'Any
        (reduce iface/join nil (map #(iface/type-of (:arg %) env) hops))))
    v))

(defn- join-shape
  "The shape join j of e passes on with outcome o, given vals, the shapes
  each step's edges carry: with no combination, for :ok the Tuple of its
  steps' :ok values, else what the first step not :ok gives with o; with
  a combination, the Tuple of its steps' values, each the shape of every
  outcome its column allows there.  Any where a step's is not known."
  [e j o vals]
  (let [{:keys [members combine]} (get-in e [:behaviour-joins j])
        graph (into {} (:behaviour-graph e))
        of (fn [m oc] (get vals [m oc]))
        joined (fn [ts] (let [t (reduce iface/join nil ts)] (or t 'Any)))
        item (fn [ts] (if (some nil? ts) 'Any (joined ts)))]
    (cond
      combine (cons 'Tuple (for [[i m] (map-indexed vector members)]
                             (item (for [w (sort-by str (get combine o))
                                         oc (if (= '_ (nth w i)) (sort-by str (keys (get graph m))) [(nth w i)])]
                                     (of m oc)))))
      (= :ok o) (cons 'Tuple (for [m members] (item [(of m :ok)])))
      :else (item (for [m members :when (contains? (get graph m) o)] (of m o))))))

(defn edge-shapes
  "What behaviour spec ctx's edges carry, inferred from its code: {:in
  {step shape} :values {[step outcome] shape}}, from the first step's
  input round the graph until nothing changes, at most max-rounds
  times, and then Any for what has not settled."
  [{:keys [e] :as ctx}]
  (let [graph (:behaviour-graph e)
        start {(ffirst graph) (or (entry-type e) 'Any)}
        ;; a step nothing has reached yet hands nothing on
        values (fn [ins]
                 (let [vs (into {} (for [[s edges] graph
                                         :when (and (contains? ins s) (not (bgraph/join-step? s)))
                                         [o t] (if (nested? s)
                                                 (for [o (keys edges)] [o (inner-shape s o)])
                                                 (step-values ctx s edges (get ins s)))]
                                     [[s o] t]))]
                   ;; what a join passes on, from what its steps pass it
                   (into vs (for [[s edges] graph
                                  :when (and (contains? ins s) (bgraph/join-step? s))
                                  o (keys edges)]
                              [[s o] (join-shape e s o vs)]))))
        ins-of (fn [vals ins]
                 (reduce (fn [acc [s edges]]
                           (reduce (fn [acc [o t]]
                                     (if (contains? ins s)
                                       (reduce #(update %1 %2 iface/join (carried ctx s %2 (get ins s) (get vals [s o])))
                                               acc (bgraph/targets t))
                                       acc))
                                   acc edges))
                         start graph))]
    (loop [ins start, n 0]
      (let [vals (values ins)
            ins' (ins-of vals ins)]
        (cond (= ins' ins) {:in ins :values vals}
              (< n max-rounds) (recur ins' (inc n))
              :else {:in (update-vals ins' (constantly 'Any))
                     :values (update-vals vals (constantly 'Any))})))))

(defn interface-shapes
  "{outcome {:shape T :derived? b}} of the outcomes of behaviour spec
  ctx: the shape its :out gives, or, where it gives none, the one
  inferred from what the edges to the outcome carry (edge-shapes), Any
  where there is no code to read."
  [{:keys [e defns] :as ctx}]
  (let [derived (delay (when defns
                         (let [{:keys [values]} (if-let [d (:shapes ctx)] @d (edge-shapes ctx))]
                           (reduce (fn [acc [s edges]]
                                     (reduce (fn [acc [o t]]
                                               (if (keyword? t) (update acc t iface/join (get values [s o])) acc))
                                             acc edges))
                                   {} (:behaviour-graph e)))))]
    (into (array-map)
          (for [o (outs-of e)
                :let [given (get (:out e) o)]]
            [o (if (some? given)
                 {:shape given :derived? false}
                 {:shape (or (get @derived o) 'Any) :derived? true})]))))

;; --- step laws: ensures, when, changes, at -------------------------------------------
;;
;; Each is a law over the inputs that reach the step, made with the same
;; closure as the step's own laws: composed from :in where its outcome
;; laws are, walked where they walk.  A law's test is a form of the
;; arriving input x and the step's result `out`: on the outcome it names,
;; the predicate holds of x and of what the step passes on.

(defn apply-pred
  "Form applying predicate p to the forms args, as many as it takes: a fn
  form's parameters replaced by them, all at once, or a call of a fn's
  name with as many as its kind gives (n)."
  [p args n]
  (if (seq? p)
    (let [k (count (second p))] (guard-of p (take k args)))
    (list* p (take n args))))

(def ^:private arity-of {:ensures 2 :when 1 :changes 2 :at 1})

(defn out-items
  "The :out laws of step, items as step-law-items gives them: for each
  of its edges to an outcome of the spec whose shape says something,
  what the step passes on has that shape."
  [{:keys [e gname spec-ns] :as ctx} step]
  (let [shapes (if-let [i (:interface ctx)] @i (interface-shapes ctx))]
    (for [[o t] (sort-by (comp str key) (get (into {} (:behaviour-graph e)) step))
          :when (keyword? t)
          :let [{sh :shape d :derived?} (get shapes t)]
          :when (not (iface/any?* sh))]
      {:kind :out :outcome o :pred sh :to t :derived d :spec-ns spec-ns
       :name (str gname ":" step ":" (name o) ":out")
       :oid (str "behaviour." gname "." step "." (name o) ".out")})))

(defn- check-of
  "The test step law sl (its kind, and the predicate or keys pred) makes
  of input x and value v."
  [{:keys [kind spec-ns]} pred x v]
  (case kind
    :changes (frame-test (vec (remove symbol? pred)) v x)
    :out (iface/shape-test spec-ns pred v)
    (apply-pred pred [x v 'vars__pre 'vars__post] (arity-of kind))))

(defn step-law-items
  "[{:kind k :outcome o :pred p :name law-name}] for step: one per outcome
  a law of e names, o nil for one of every outcome; each `at`, the
  step's own and every step's, joined into one."
  [e gname step]
  (let [sls (:behaviour-step-laws e)
        graph (:behaviour-graph e)
        ;; the value entering the first step is :in, which no code makes,
        ;; unless an edge leads back to it
        outside? (and (= step (ffirst graph)) (not-any? #(= step %) (mapcat (comp vals second) graph)))
        ats (concat
              ;; a step named by a state: what reaches it is in the state
              (some-> (get (bgraph/step-states e) step) vector)
              (for [{:keys [kind all] st :step} sls
                    :when (and (= :at kind) (or (= st step) (and (= :all st) (not outside?))))]
                all))
        base (str gname ":" step)]
    (concat
      (for [{:keys [kind all by] st :step} sls
            :when (and (= st step) (not= :at kind))
            [o p] (if by (sort-by (comp str key) by) [[nil all]])
            it (cons {:kind kind :outcome o :pred p
                      :name (str base (when o (str ":" (name o))) ":" (name kind))
                      :oid (str "behaviour." gname "." step (when o (str "." (name o))) "." (name kind))}
                     ;; each clause of a guard's `and` rules out something the
                     ;; others do not, as a graph of types' guard's clauses do
                     (when (= :when kind)
                       (let [cs (guard-clauses p)]
                         (for [i (range (count cs))]
                           {:kind :when-clause :outcome o :pred p :clause i
                            :name (str base ":" (name o) ":when." (inc i))
                            :oid (str "behaviour." gname "." step "." (name o) ".when." (inc i))}))))]
        it)
      (when (seq ats)
        [{:kind :at :preds ats :name (str base ":at") :oid (str "behaviour." gname "." step ".at")}]))))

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
    (let [ts (map #(apply-pred % [x (bvars/vars-now (:e ctx))] 1) (:preds it))] (if (next ts) (cons 'and ts) (first ts)))
    (let [[t v] (outcome-test ctx step outcomes (:outcome it))
          ;; an :out law is of what the edge passes on
          v (if (= :out (:kind it)) (bgraph/passing (:e ctx) step (:outcome it) v) v)
          c (check-of it (:pred it) x v)
          ;; a frame lets change only the vars it names
          c (if-let [vt (when (= :changes (:kind it)) (bvars/var-frame-test (:e ctx) (:pred it)))] (list 'and c vt) c)]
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
                (contains? own o) {:fs [(fn [x] (bvars/call-step (:e ctx) step x
                                                                 (list 'if (tag-test [o] 'out)
                                                                       (check-of it (:pred it) x (value-form false 'out)) true)))]}
                :else {:why (str "no code path of `" step "` that gives " o " is one writ reads")}))]
    (cond
      (not= 1 (count ps)) {:why (str "`" step "` takes " (count ps) " arguments")}
      (some :why obs) {:why (:why (first (filter :why obs)))}
      :else (let [fs (mapcat :fs obs)
                  ;; the vars it hands on are those it was entered with (chained-var-problem)
                  vars? (seq (bvars/declared (:e ctx)))]
              {:f (fn [x] (let [ts (map #(% x) fs)
                                t (if (next ts) (cons 'and ts) (first ts))]
                            (if vars?
                              (list 'let ['vars__pre (bvars/vars-now (:e ctx)) 'vars__post 'vars__pre] t)
                              t)))}))))

(defn- interface-laws
  "The laws of item it, an ensures or an :out law on nested step, against
  that spec's interface alone: for every value of its :in and of each
  outcome's :out shape, the relation holds, or the value has the shape
  this spec's :out gives.  One per outcome."
  [gname step outs it]
  (let [[_ ie] (spec-of step)
        in-t (entry-type ie)
        out? (= :out (:kind it))
        shown (pr-str (if (seq? (:pred it)) (nth (:pred it) 2) (:pred it)))]
    (for [o (if (:outcome it) [(:outcome it)] outs)
          :let [inner (inner-shape step o)]]
      {:name (symbol (if (:outcome it) (:name it) (str gname ":" step ":" (name o) ":ensures")))
       :oid (str "behaviour." gname "." step "." (name o) (if out? ".out" ".ensures"))
       :prop (if out?
               (list 'forall ['out inner] (check-of it (:pred it) nil 'out))
               (list 'forall ['in in-t 'out inner] (check-of it (:pred it) 'in 'out)))
       ;; about the nested spec's interface, not the code
       :guard-law true :step-of gname :relies #{step}
       :explain (if out?
                  (str step "'s " o " ends the run in " (:to it) ", whose shape is " shown
                       ", but " step "'s :out interface does not promise it: some value of " o "'s shape, "
                       (pr-str inner) ", is not one")
                  (str "the graph relies on " step "'s ensures for " o ", " shown
                       ", but its :out interface does not promise it: some value of its :in and of "
                       o "'s shape break it"))})))

(defn- clause-law
  "{:laws [...]} of clause item it of a guard of step: some input that
  reaches it fails the clause while the guard's other clauses hold, its
  result read as the guard reads it; or {:note why}.  About the spec's
  guard, not the code, as a graph of types' clause laws are."
  [ctx step outs r exists it law]
  (cond
    (:walk r) {:note "its inputs are walked, and only a composed law can ask for one that fails a clause"}
    (chained? ctx step) {:note "the steps call each other, so the step's result is not what its guard reads"}
    :else (let [p (:pred it)
                [ps] (rest p)
                cs (guard-clauses p)
                [_ v] (outcome-test ctx step outs (:outcome it))
                ;; a guard over the vars reads them as the step is entered and leaves them
                test-of (fn [c x] (apply-pred (list 'fn ps c) [x v 'vars__pre 'vars__post] (count ps)))
                i (:clause it)]
            {:laws [(cond-> (assoc law
                                   :prop (exists (fn [x] (bvars/call-step (:e ctx) step x
                                                                          (list* 'and (list 'not (test-of (nth cs i) x))
                                                                                 (map #(test-of % x) (concat (take i cs) (drop (inc i) cs)))))))
                                   :step-of (:gname ctx))
                      ;; a guard of the input alone is the spec's; one over the vars ranges
                      ;; over them, as the step's laws do
                      (not (bvars/var-item? (:e ctx) it)) (assoc :guard-law true))]})))

(defn- chained-var-problem
  "Why the laws over the vars of step, which calls the steps it leads to in its own code,
  cannot be read off its code paths, or nil: they are, with the vars as it hands on to the
  next step those it was entered with, so only where its own code updates none of them."
  [{:keys [e]} step]
  (when-let [ups (seq (sort (bvars/own-updates e step)))]
    (str "`" step "` updates " (str/join ", " (map #(str "`" % "`") ups))
         " in its own code before it calls the step it leads to, and a law of what it hands on reads the vars"
         " as the code path does not keep them")))

(defn- code-hop-problem
  "Why a law over the vars of the step reach r leads to cannot be composed, or nil: a hop on
  its way is one a step makes in its own code (calling the next), and that step updates a
  var itself, which the hop, read off the code, does not carry."
  [ctx r]
  (first (for [p (:paths r), h p
               :when (and (not (:run h)) (not (:root h)) (not (:join h)) (symbol? (:from h)))
               :let [why (chained-var-problem ctx (:from h))]
               :when why]
           why)))

(defn- item-laws
  "{:laws [...]} of step law item it of step, over what reaches it, r,
  closed by closure; or {:note why} when it is not checked."
  [{:keys [e gname] :as ctx} {:keys [spec-ns depth step edges r closure exists]} it]
  (let [outs (sort-by str (keys edges))
        law (fn [prop] {:name (symbol (:name it)) :oid (:oid it) :prop prop
                        :explain (step-law-explain it step)})
        body (fn [x] (result-body ctx step outs it x))]
    (cond
      (and (nested? step) (contains? #{:ensures :out} (:kind it))) {:laws (interface-laws gname step outs it)}
      (:none r) {:note (:none r)}
      (= :when-clause (:kind it)) (clause-law ctx step outs r exists it (law nil))
      (and (chained? ctx step) (not= :at (:kind it)) (bvars/var-item? (:e ctx) it) (chained-var-problem ctx step))
      {:note (chained-var-problem ctx step)}
      (and (bvars/var-item? (:e ctx) it) (code-hop-problem ctx r))
      {:note (code-hop-problem ctx r)}
      ;; a walk keeps the vars each step was entered with and left (brun/*vars*), which a
      ;; law over them reads as a composed one does
      (:walk r) {:laws [(assoc (law (list 'forall ['in (entry-type e)]
                                          (list `brun/visits-meet? (str spec-ns) (str step) (when-not (nested? step) step)
                                                'in depth
                                                (if (seq (bvars/declared e))
                                                  (list 'fn ['in__0 'out 'vars__pre 'vars__post]
                                                        (walk/prewalk-replace {(bvars/vars-now e) 'vars__pre} (body 'in__0)))
                                                  (list 'fn ['in__0 'out] (body 'in__0))))))
                               :walked (:walk r))]}
      (= :at (:kind it)) {:laws [(cond-> (law (closure body))
                                   ;; what a nested spec hands on is its interface's, which
                                   ;; no code here makes: a law about the interface
                                   (and (seq (:paths r)) (every? #(and (seq %) (every? :root %)) (:paths r)))
                                   (assoc :guard-law true :step-of gname))]}
      (chained? ctx step) (let [{:keys [f why]} (chained-body ctx step edges it)]
                            (if f {:laws [(law (closure f))]} {:note why}))
      :else {:laws [(law (closure (fn [x] (bvars/call-step e step x (body x)))))]})))

(defn step-law-laws
  "The step laws of fn or nested step over what reaches it, r (reach-of),
  closed by closure: {:laws [...] :notes [why ...]}."
  [spec-ns {:keys [e gname] :as ctx} depth step edges r closure]
  (reduce (fn [acc it]
            (let [;; a loop root's `at` is its invariant: it ranges over what arrives
                  ;; at the root, :in and what comes round the loop
                  [r closure] (if (and (= :at (:kind it)) (:arrivals r))
                                [(:arrivals r) (first (step-props spec-ns ctx step (:arrivals r) depth))]
                                [r closure])
                  {:keys [laws note]} (item-laws ctx {:spec-ns spec-ns :depth depth :step step :edges edges
                                                      :r r :closure closure
                                                      :exists (when-not (:none r) (second (step-props spec-ns ctx step r depth)))}
                                                 it)]
              (cond-> (update acc :laws into laws)
                note (update :notes conj (str "`" (:name it) "` is not checked: " note)))))
          {:laws [] :notes []}
          (concat (step-law-items e gname step) (out-items ctx step))))

(defn value-laws
  "The laws of step of behaviour spec e as tests of the values a recorded
  run kept there (writ.spec.recorded), ctx the laws' context (law-ctx,
  with :spec-ns): [{:name :kind :outcome :needs :explain :test}], :test
  a fn form of the value that reached the step and what it passed on,
  :needs which of the two, #{:in :out}, it reads.  Its step laws and
  the :out laws of its edges to the spec's outcomes, as the laws make
  them; a join has only the latter."
  [e step ctx]
  (for [it (concat (when-not (bgraph/join-step? step) (step-law-items e (graph-name e) step)) (out-items ctx step))
        :let [{:keys [kind pred]} it, [x v] ['in__rec 'out__rec]]]
    {:name (:name it) :kind kind :outcome (:outcome it) :vars? (boolean (seq (:behaviour-vars e)))
     :needs (cond-> (cond (= :out kind) #{:out}
                          (or (= :at kind) (and (= :when kind) (< (if (seq? pred) (count (second pred)) 1) 2))) #{:in}
                          :else #{:in :out})
              (bvars/var-item? e it) (conj :vars))
     :explain (step-law-explain it (if (bgraph/join-step? step) (bgraph/join-shown e step) step))
     :test (bvars/value-test e it x v (if (= :at kind) (result-body ctx step nil it x) (check-of it pred x v)))}))

(defn- loop-laws
  "The law of loop root step, of reach r, that the loop keeps its type:
  `g:step#loop`, that every value that comes round to it, from any value
  of its type that meets its invariant, is of its type again.  With its
  `at` law, over the same arrivals, it is the step of an induction round
  the loop; :in, of its type, is the base."
  [spec-ns {:keys [gname] :as ctx} depth step r]
  (let [t (:type r)
        ps (vec (remove empty? (:paths (:arrivals r))))]
    (when (and (seq ps) (not (iface/any?* t)))
      (let [ar {:paths ps :binders (binders-of (:e ctx) ps) :type (entry-type (:e ctx))}
            [closure] (step-props spec-ns ctx step ar depth)]
        [{:name (symbol (str gname ":" step "#loop"))
          :oid (str "behaviour." gname "." step ".loop")
          :prop (closure (fn [x] (iface/shape-test spec-ns t x)))
          :explain (str "the steps after the loop through " step " range over any " (pr-str t)
                        (when (invariant ctx step) " that meets its `at`")
                        ", so what comes round to " step " must be one again")}]))))

(defn- with-relies
  "Laws, each marked with the nested specs whose interfaces reach r's
  paths start at (:relies), with those it marks already."
  [r laws]
  (let [rel (relies-of r)]
    (if (empty? rel) laws (map #(update % :relies (fnil into #{}) rel) laws))))

(defn step-laws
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
                     ;; a step a join combines by default may give any of the join's
                     ;; outcomes, and need not give each; the join's edges' laws say
                     ;; which some input gives
                     (when-not (when-let [j (bgraph/joined-by (:e ctx) step)]
                                 (nil? (get-in ctx [:e :behaviour-joins j :combine])))
                       (for [o outs]
                         {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o))
                          :prop (exists (if walk o (tagged [o])))
                          :explain (str "the graph says " step " can give " o ", but no generated input makes it")}))))]
    (with-relies r
      (concat (cond walk (map #(assoc % :walked walk) laws)
                    (:none r) laws
                    :else (concat laws (same-laws ctx step closure)
                                  (bvars/shape-laws ctx step closure)
                                  (when (:loop-root r) (loop-laws spec-ns ctx depth step r))))
              (:laws (step-law-laws spec-ns ctx depth step edges r closure))))))

(defn join-reach
  "What reaches join j, as paths through it to each of its outcomes:
  {o {:paths [..] :binders [..]}}, from what reaches the step whose edge
  starts its steps (reach-of); or {:walk why} / {:none why} as that
  step's."
  [ctx j]
  (let [e (:e ctx)
        {:keys [from]} (bgraph/fork-of e j)
        i (first (keep-indexed (fn [i [s]] (when (= s from) i)) (:behaviour-graph e)))
        r (when i (reach-of ctx i from))]
    (cond (nil? r) {:none "no `all` starts the steps it joins"}
          (or (:walk r) (:none r)) r
          ;; the step that starts the join's steps runs it in its own code
          (chained? ctx from) (assoc r :chained from)
          :else
          {:by (into {} (for [o (keys (get (into {} (:behaviour-graph e)) j))]
                          (let [ps (vec (for [p (:paths r), h (join-hops ctx j o)] (conj p h)))]
                            [o {:paths ps :type (:type r)
                                :binders (or (:binders r) (when (every? #(not (:root (first %))) ps)
                                                            ['in (:type r)]))}])))})))

(defn- chained-join-laws
  "The laws of join j whose steps step fork starts and joins in its own
  code, over what reaches fork, jr: per edge, `g:j:o`, that some input
  takes a path of fork's code that gives o; per edge to an outcome of
  the spec, `g:j:o:out`, that what each path of fork's code that ends
  the run there returns has the outcome's shape."
  [spec-ns {:keys [gname e routing defns] :as ctx} depth j edges jr]
  (let [fork (:chained jr)
        [param :as ps] (returns/params-of defns fork)
        [closure exists] (step-props spec-ns ctx fork jr depth)
        ts (filter #(and (= j (:from %)) (= fork (:by %))) (:transitions routing))
        shown (bgraph/join-shown e j)
        base (str gname ":" j)
        oid (str "behaviour." gname "." j)
        shapes @(:interface ctx)
        or* #(if (next %) (cons 'or %) (first %))
        and* #(if (next %) (cons 'and %) (first %))]
    (when (= 1 (count ps))
      (concat
        (for [o (sort-by str (keys edges))
              :let [cs (distinct (map #(as-law-form (cons 'and (:conds (:path %)))) (filter #(= o (:outcome %)) ts)))]
              :when (and (seq cs) (every? some? cs))]
          {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o))
           :prop (exists (fn [x] (list 'let [param x] (or* cs))))
           :explain (str "the graph says " shown " can give " o ", but no generated input makes " fork
                         "'s code take a path that gives it")})
        (for [[o t] (sort-by (comp str key) edges)
              :when (keyword? t)
              :let [{sh :shape d :derived?} (get shapes t)]
              :when (not (iface/any?* sh))
              :let [fs (distinct (for [{:keys [path]} (filter #(and (= o (:outcome %)) (= :returns (:how %))) ts)]
                                   (as-law-form (list 'if (cons 'and (:conds path))
                                                      (iface/shape-test spec-ns sh (second (:closed path)))
                                                      true))))]
              :when (and (seq fs) (every? some? fs))]
          {:name (symbol (str base ":" (name o) ":out")) :oid (str oid "." (name o) ".out")
           :prop (closure (fn [x] (list 'let [param x] (and* fs))))
           :explain (str "what " shown " passes on with " o " ends the run in " t ", so it must have the shape "
                         (if d "writ infers for " "the spec's :out gives ") t ", " (pr-str sh))})))))

(defn join-laws
  "The laws of join j, which has no code: per edge, `g:j:o`, that some
  input that reaches it gives o, its steps' results combined; and per
  edge to an outcome of the spec, `g:j:o:out`, that what it passes on
  has the outcome's shape.  Walked where the step that starts its steps
  walks, then only `g:j:o`.  Where that step joins them in its own code,
  read from its code (chained-join-laws)."
  [spec-ns ctx depth j edges]
  (let [{:keys [gname e]} ctx
        jr (join-reach ctx j)
        shown (bgraph/join-shown e j)
        base (str gname ":" j)
        oid (str "behaviour." gname "." j)
        shapes @(:interface ctx)]
    (cond
      (:none jr) []
      (:chained jr) (chained-join-laws spec-ns ctx depth j edges jr)
      (:walk jr)
      (for [o (sort-by str (keys edges))]
        {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o)) :walked (:walk jr)
         :prop (list 'exists ['in (entry-type e)] (list `brun/takes? (str spec-ns) (str j) nil o 'in depth))
         :explain (str "the graph says " shown " can give " o ", but no generated input makes it")})
      :else
      (concat
        (for [o (sort-by str (keys edges))
              :let [r (get-in jr [:by o])
                    [_ exists] (step-props spec-ns ctx j r depth)]]
          {:name (symbol (str base ":" (name o))) :oid (str oid "." (name o))
           :prop (exists (fn [_] true))
           :explain (str "the graph says " shown " can give " o ", its steps' outcomes combined, but no generated input makes it")})
        (for [[o t] (sort-by (comp str key) edges)
              :when (keyword? t)
              :let [{sh :shape d :derived?} (get shapes t)]
              :when (not (iface/any?* sh))
              :let [[closure] (step-props spec-ns ctx j (get-in jr [:by o]) depth)]]
          {:name (symbol (str base ":" (name o) ":out")) :oid (str oid "." (name o) ".out")
           :prop (closure (fn [v] (iface/shape-test spec-ns sh v)))
           :explain (str "what " shown " passes on with " o " ends the run in " t ", so it must have the shape "
                         (if d "writ infers for " "the spec's :out gives ") t ", " (pr-str sh))})))))

(defn nested-laws
  "The step laws of nested step, at index i of the graph: its ensures,
  against its interface, and what reaches it."
  [spec-ns ctx depth [i [step edges]]]
  (let [r (reach-of ctx i step)
        [closure] (step-props spec-ns ctx step r depth)]
    (update (step-law-laws spec-ns ctx depth step edges r closure) :laws #(with-relies r %))))

;; --- temporal patterns: the laws for what the values decide ----------------------------
;;
;; A pattern the graph neither keeps nor breaks (pattern-analysis) is a
;; law.  Where every step a run may break it at has a finite set of paths
;; from the first step, as the step laws compose, the law runs each path
;; with the pattern's monitor beside it: the monitor is stepped as the law
;; is made, a predicate on a value becomes a test of that value, and the
;; law asks that no edge the path takes breaks the pattern.  It names the
;; target's fns and the spec's predicates only, so it may be proved and
;; the kernel can check it.  Where a loop or a nested spec leads to such a
;; step, or leads-to may wait round a loop, the law walks runs instead.

(defn- paths-to
  "The paths from the first step to s, for a pattern law: {:paths [..]}
  or {:walk why}."
  [ctx s]
  (let [entry (ffirst (:behaviour-graph (:e ctx)))
        r (cond (nested? s) {:walk (str "a run may break it at `" s "`, a nested spec")}
                (= s entry) (if-let [c (loop-into ctx s)]
                              {:walk (str "a loop leads to `" s "`, " (str/join " -> " c))}
                              {:paths [[]]})
                :else (paths-into ctx s))]
    (cond (:none r) {:walk (:none r)}
          (and (:walk r) (not (nested? s)) (not= s entry)) {:walk (str "a run may break it at `" s "`, and " (:walk r))}
          ;; a path from a nested spec's interface or a loop's root starts mid-run,
          ;; where the pattern's monitor cannot be stepped from the first step
          (some #(:root (first %)) (:paths r))
          (let [h (first (first (filter #(:root (first %)) (:paths r))))]
            {:walk (str "a run may break it at `" s "`, and "
                        (if (= :nested (:root h))
                          "a nested spec leads to it"
                          (str "a loop leads to it, "
                               (str/join " -> " (find-cycle (step-edges (:e ctx)) (:from h))))))})
          (some #(some (complement :o) %) (:paths r)) {:walk "the steps call each other"}
          :else r)))

(defn- pattern-env
  "What writ.spec.temporal makes e's pattern laws from, ctx's."
  [{:keys [e] :as ctx}]
  (let [{:keys [forks why]} (bjoin/pattern-forks e #(outcome-hop ctx %1 %2) max-paths)]
    {:named (pattern-names e) :analysis-of #(pattern-analysis e %) :graph (into {} (:behaviour-graph e))
     :entry (ffirst (:behaviour-graph e))
     :paths-to #(paths-to ctx %)
     ;; the environment moves every run, whichever steps a pattern names
     :walk-all (when (env/env? e) {:walk "events from outside move its runs" :searched true})
     :chained? (any-chained? ctx)
     :in-type (entry-type e) :hop-of #(outcome-hop ctx %1 %2) :nested? nested?
     :forks forks :joins (:behaviour-joins e) :combine #(bgraph/combined e %1 %2)
     :concurrent why
     :pred-form #(apply-pred %1 [%2] 1)}))

(defn pattern-readings
  "How each temporal pattern of ctx's spec is checked (writ.spec.temporal/readings)."
  [ctx]
  (temporal/readings (pattern-env ctx)))

(defn pattern-obligations
  "An obligation for each temporal pattern of e: its id, and what the
  graph alone makes of it."
  [e]
  (for [[nm p] (pattern-names e)]
    {:id (temporal/oid (graph-name e) nm) :law (symbol nm)
     :text (temporal/obligation-text p (try (pattern-analysis e p) (catch Throwable _ {:verdict :law})))}))

(defn- pattern-laws
  "The laws of ctx's patterns the values decide: composed from :in, or
  walking runs from it, each at most depth steps."
  [spec-ns {:keys [e gname] :as ctx} depth]
  (temporal/laws (pattern-readings ctx) gname (entry-type e) {:spec spec-ns :depth depth}
                 (fn [nm] (cond-> (list `brun/pattern-holds? (str spec-ns) nm 'in depth
                                        (into {} (for [st (sort (step-fns e))] [(str st) st])))
                            ;; the target's fns the events call, which the runs depend on
                            (env/env? e) (concat [(benv/uses spec-ns e)])))))

(defn law-ctx
  "What behaviour spec e's laws are made from: its graph, the target's
  lowered defns, the predicates and the routing."
  ([e] (let [defns (defns-of e)] (law-ctx e defns (routing e defns))))
  ([e defns routed]
   (let [ctx {:e e :gname (graph-name e) :defns defns
              :preds (predicates e (refines-of e))
              :routing routed
              :pairs (into {} (for [s (step-fns e)] [s (pairs? e defns s)]))}
         ctx (assoc ctx :shapes (delay (edge-shapes ctx)))]
     (assoc ctx :interface (delay (interface-shapes ctx))
                :loop-roots (delay (loop-roots* ctx))
                :var-effects (delay (bvars/step-effects e))))))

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
                   :when (not (env/wait-step? e step))
                   :let [r (if (bgraph/join-step? step) (join-reach ctx step) (reach-of ctx i step))]
                   :when (or (:walk r) (:none r))]
               (if (:walk r)
                 (str "step `" step "`: " (:walk r) ", so its laws walk the graph from :in and are only tested")
                 (str "step `" step "`: " (:none r) ", so it has no laws over what reaches it; an ann of its input gives it some")))
             (for [[i [step edges]] (map-indexed vector (:behaviour-graph e))
                   :when (not (bgraph/join-step? step))
                   :when (not (env/wait-step? e step))
                   :let [r (reach-of ctx i step)
                         [closure] (when-not (:none r) (step-props nil ctx step r 1))]
                   note (:notes (step-law-laws nil ctx 1 step edges r closure))]
               note)
             (when (= :graph (:kind (:routing ctx)))
               [(str "`" (:fn (:routing ctx)) "` routes through writ.run, which follows the graph: the routing"
                     " is the graph, so there is no routing to check")])
             (for [{:keys [path why]} (:open (:routing ctx))]
               (str "`" (:fn (:routing ctx)) "` takes a path whose route writ cannot check, " why ": "
                    (routing/show path)))
             (keep temporal/note (pattern-readings ctx))
             (bvars/effect-notes e))))))

(defn- law-shown
  "How a law of ctx's is shown in a report, as its code reads it: the
  closed form of each destructured name on the routing's paths, as a law
  says it, to the name (:names), and each step's parameter a pattern in
  its parameter list stands for, to the pattern (:params); nil when
  there is none (writ.spec.report)."
  [{:keys [defns routing]}]
  (let [names (into {} (for [{:keys [path]} (:transitions routing)
                             [k nm] (:names path)
                             :let [k' (as-law-form k)]
                             :when k']
                         [k' nm]))
        params (into {} (for [[_ {:keys [params]}] defns
                              p params
                              :let [pat (:writ/pattern (meta p))]
                              :when pat]
                          [p pat]))]
    (when (or (seq names) (seq params))
      {:names names :params params})))

(defn depth-of
  "The most steps a walked run of behaviour spec e takes: the check's
  :depth, else the spec's, else default-depth."
  [e opts]
  (or (:depth opts) (:depth e) (if (env/reactive? e) env/reactive-depth default-depth)))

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
  and `g:step:at`, range over the same inputs (step-law-laws).  Each law
  carries :shown, how its report names the code's destructured values
  (law-shown)."
  ([spec-ns e] (behaviour-laws spec-ns e {}))
  ([spec-ns e opts]
   (when (and (:behaviour-graph e) (entry-type e))
     (let [ctx (assoc (law-ctx e) :spec-ns spec-ns)
           depth (depth-of e opts)
           shown (law-shown ctx)]
       (cond->> (vec (concat
                       (for [[_ [step edges] :as entry] (map-indexed vector (:behaviour-graph e))
                             :when (not (env/wait-step? e step))
                             law (cond (nested? step) (:laws (nested-laws spec-ns ctx depth entry))
                                       (bgraph/join-step? step) (join-laws spec-ns ctx depth step edges)
                                       :else (step-laws spec-ns ctx depth entry))]
                         law)
                       (route-laws ctx)
                       (passes-laws ctx)
                       ;; laws over runs from :in: the vars start as the source gives them
                       (map #(assoc % :from-init true) (concat (pattern-laws spec-ns ctx depth)
                                                               (benv/env-laws spec-ns e (graph-name e) depth)))))
         shown (mapv #(assoc % :shown shown))
         true (mapv #(update % :prop (fn [p] (bgraph/with-mapped-calls e p))))
         ;; every law ranges over the spec's vars too, set before it runs; a law over runs
         ;; from :in starts them where the program's runs do
         true (mapv #(bvars/law-with-vars e %)))))))
