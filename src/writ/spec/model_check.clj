(ns writ.spec.model-check
  "Model checking a behaviour spec's invariants: the search (writ.spec.model-search) runs in
  Jolt, untrusted, as proof search does, and its verdicts are certified.

  `(model-check {...})` in a behaviour spec asks for it.  Each `invariant` of the spec is
  checked in every state the runs reach from the initial states:

    :violated      a state breaks it: the shortest run to it, an EDN writ.trace replayed
                   against the spec (each event by its `on`, each step by its code, run
                   again) before it is reported
    :proved        the search saw every state and the reachable set R is a certificate:
    :tested        writ's laws, `g#model:inv:...`, say the first step's inputs meet the
                   invariant, and every transition of the graph from a state of R reaches a
                   state of R that meets it.  They are #104's obligations
                   (writ.spec.behaviour-induction) for the invariant strengthened by
                   membership of R, so writ's kernel checks that they make it hold of every
                   reachable state (writ.lean.reachable, `holds%`), over the same transition
                   system.  Its verdict rests on the routing laws as #104's does.
    :inconclusive  a bound cut the search (:max-steps, :max-states, a state constraint that
                   left out a successor): the invariant holds of the states seen
    :unproved      what the certificate cannot state (a fork, a nested spec, a step with no
                   type for the first step's law), a law of it that failed, or a search the
                   spec gave nothing to start from; with the reason

  The certificate, as Veil's model checker would have it (Apache-2.0, Veil/Core/Tools/
  ModelChecker/TransitionSystem.lean, Synthesizer/Soundness.lean: invariant_of_inductive),
  is the reachable set as an inductive invariant: Init ⊆ R, R closed under Next, Inv on R.
  The first step's position is all of its carrier (so Init ⊆ R is the first step's law over
  its type, as #104 states it); every other position's R is the finite set the search
  found, written into each law as a literal and tested by Clojure's `=`, and each law ranges
  over a chunk of :chunk states of its start (`every?` over a literal), so the laws for one
  transition together range over all of R there.  Membership up to `=` takes a state the
  code builds otherwise (a list for a vector) as the one R holds; the search keys states
  so that it never merges two such, so each one it reached has its own law."
  (:require [clojure.string :as str]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.env-run :as env-run]
            [writ.spec.model-search :as ms]
            [writ.spec.nondet :as nd]
            [writ.trace :as trace]))

;; --- what the spec asks ----------------------------------------------------------------------

(defn options
  "The spec's `model-check` options, or nil when it declares none."
  [e]
  (last (:behaviour-model-checks e)))

(defn declared?
  "Does behaviour spec e ask for model checking?"
  [e]
  (boolean (seq (:behaviour-model-checks e))))

(def default-chunk
  "The states of R one certificate law ranges over."
  64)

(defn- arity [p] (when (and (seq? p) (= 'fn (first p)) (vector? (second p))) (count (second p))))

(defn- sym-vars [vs] (into {} (for [[k v] vs] [(symbol (name k)) v])))

(defn- constraint-fn
  "The spec's state constraint as (fn [step value vars]).  Its form is a predicate, (fn [s]
  ..) or (fn [s v] ..), v the vars by name, of every state; or a map {step predicate} that
  constrains the states at the steps it names, the rest free.  A predicate that throws on
  a state is an error of the spec's, reported, not a state left out."
  [spec-ns form]
  (when form
    (let [one (fn [p] (let [f (brun/pred-fn (symbol spec-ns) p)]
                        (fn [x vs]
                          (try (if (= 2 (arity p)) (f x (sym-vars vs)) (f x))
                               (catch Throwable t
                                 (throw (ex-info (str "the state constraint " (pr-str p) " throws on " (pr-str x)
                                                      ": " (ex-message t))
                                                 {::ms/refused true} t)))))))]
      (if (map? form)
        (let [fs (into {} (for [[step p] form] [step (one p)]))]
          (fn [step x vs] (if-let [f (get fs step)] (f x vs) true)))
        (let [f (one form)] (fn [_ x vs] (f x vs)))))))

;; --- the invariants at a state ---------------------------------------------------------------

(defn broken
  "The invariants of e that state {:step :value :vars} breaks, by name."
  [spec-ns e {:keys [step value vars]}]
  (vec (for [inv (ind/invariants e)
             :when (seq (ind/preds-at inv step))
             :when (not (try (ind/meets? spec-ns inv step value (sym-vars vars)) (catch Throwable _ false)))]
         (:name inv))))

;; --- the search, once per spec --------------------------------------------------------------

(def ^:private searched (atom {}))

(defn search
  "The search of spec-ns's spec e for its model check: the state graph, stopped at the first
  state that breaks an invariant; or {:refused why}.  Kept per spec and options, as the
  laws and the summary both read it."
  [spec-ns e]
  (let [o (options e)
        k [(symbol spec-ns) o (ind/invariants e) (:behaviour-graph e) (:behaviour-ons e)]]
    (or (get @searched k)
        (let [r (try (ms/explore spec-ns (assoc (select-keys o [:inputs :max-steps :max-states])
                                                :constraint (constraint-fn spec-ns (:constraint o))
                                                :goal #(seq (broken spec-ns e %))))
                     (catch clojure.lang.ExceptionInfo x
                       (if (::ms/refused (ex-data x)) {:refused (ex-message x)} (throw x))))]
          (swap! searched assoc k r)
          r))))

(defn bound
  "Why graph g does not hold every reachable state, or nil when it does."
  [g]
  (let [{:keys [kind depth max why]} (:termination g)]
    (cond (= :reached-depth-bound kind) {:kind kind :why (str "the search stopped at --max-steps " depth)}
          (= :max-states kind) {:kind kind :why (str "the search stopped at " max " states")}
          (= :open kind) {:kind kind :why why}
          (pos? (:constrained g)) {:kind :state-constraint
                                   :why (str "the state constraint left out " (:constrained g) " successors")})))

;; --- the certificate ------------------------------------------------------------------------

(defn- vars-of
  "The vars of state st in the order e declares them."
  [e st]
  (mapv #(get (:vars st) (keyword (str (first %)))) (bvars/declared e)))

(defn- as-r
  "State st as a membership predicate compares it: its value, or [value vars]."
  [e st]
  (if (seq (bvars/declared e)) [(:value st) (:vars st)] (:value st)))

(defn- member-pred
  "Membership of position p's states R in g, as a predicate (fn [s] ..), or (fn [s v] ..)
  with vars, v the vars by name.  :scan tries each state of R; :witness only those whose
  indices in R the law binds to js__m (the successors the search found of the state a law
  starts from), which says no more: a state equal to R's j-th is in R.  At the first step
  there is none without vars (any value is a state there); with vars, a state there has the
  vars as they start (vs0), or is one of R's."
  [e g p first? vs0 how]
  (let [vars? (seq (bvars/declared e))
        rs (vec (for [st (:states g) :when (= p (:step st))
                      :when (not (and first? (= vs0 (:vars st))))]
                  (as-r e st)))
        x (if vars? '[s__m v__m] 's__m)
        in-r (if (and (= :witness how) (not first?))
               (list 'clojure.core/some (list 'clojure.core/fn '[j__m] (list 'clojure.core/= x (list 'clojure.core/nth (list 'quote rs) 'j__m)))
                     'js__m)
               (list 'clojure.core/some (list 'clojure.core/fn '[r__m] (list 'clojure.core/= 'r__m x)) (list 'quote rs)))]
    (cond (and first? (not vars?)) nil
          first? (list 'fn '[s__m v__m] (list 'clojure.core/or (list 'clojure.core/= 'v__m (list 'quote vs0)) in-r))
          vars? (list 'fn '[s__m v__m] in-r)
          :else (list 'fn '[s__m] in-r))))

(defn- domain
  "The states of g at the start of transition tr, as a law ranges over them: [value var ..
  js], js the indices, among the states at tr's target, of the state's successors there."
  [e g tr first? vs0]
  (let [at-to (vec (for [st (:states g) :when (= (:to tr) (:step st))
                         :when (not (and first? (= vs0 (:vars st))))]
                     (:id st)))
        index (zipmap at-to (range))
        succs (group-by :from (:edges g))]
    (vec (for [st (:states g) :when (= (:from tr) (:step st))]
           (-> (into [(:value st)] (vars-of e st))
               (conj (vec (distinct (keep #(index (:to %)) (get succs (:id st)))))))))))

(defn- unstated
  "Why the model checker cannot state transition tr's law, or nil."
  [{:keys [e] :as ctx} first-step tr]
  (cond
    (contains? #{:fork :join} (:kind tr)) (str "`" (:from tr) "` starts steps at once, which the model checker does not take")
    (= :nested (:kind tr)) (str "`" (:from tr) "` is a nested spec, which the model checker does not take")
    (and (= first-step (:from tr)) (not (:inputs (options e))) (nil? (ind/carrier-of ctx first-step)))
    (str "the first step `" first-step "` has no type its inputs range over (give it an ann of one parameter)")
    (and (= :env (:kind tr)) (some (fn [[_ f]] (contains? '#{Int Nat} f)) (:with tr)))
    (ind/why-unstated ctx tr)))

(defn- resolved-sets
  "Env transition tr with each parameter's set that is a constant written as the literal
  vector of its items, in the order the search draws them, so a law over it reads no set
  of writ's (the kernel models no writ fn); a set that depends on the state is kept."
  [{:keys [spec-ns]} tr]
  (if (= :env (:kind tr))
    (update tr :with (fn [ps] (mapv (fn [[k f]]
                                      (let [s (try (env-run/set-of (symbol spec-ns) f) (catch Throwable _ nil))]
                                        (if (and s (not (fn? s)) (not (contains? '#{Int Nat} s)))
                                          [k (list 'quote (vec (nd/items s)))]
                                          [k f])))
                                    ps)))
    tr))

(defn- law-name [ctx inv & parts] (symbol (apply str (:gname ctx) "#model:" (:name inv) parts)))

(defn- cert-law [ctx inv suffix prop explain]
  {:name (law-name ctx inv suffix) :oid (str "behaviour.model." (:gname ctx) "." (:name inv) (str/replace suffix ":" "."))
   :prop prop :explain explain :certificate true :invariant (:name inv)})

(defn certificate
  "The laws of invariant inv's certificate from graph g: {:init law :transitions [{:tr
  :laws [..]} | {:tr :unstated why}]}."
  [{:keys [e] :as ctx} inv g]
  (let [first-step (ffirst (:behaviour-graph e))
        vs0 (ms/initial-vars e)
        chunk (or (:chunk (options e)) default-chunk)
        claimed (set (ind/claimed-positions e inv))
        J-of (fn [how] (let [A (into {} (for [p claimed] [p (member-pred e g p (= p first-step) vs0 how)]))]
                         (fn [p] (vec (concat (ind/preds-at inv p) (when-let [a (get A p)] [a]))))))
        J (J-of :scan)
        Jw (J-of :witness)
        law (fn [tr suffix prop explain] (cert-law ctx inv (str ":" (:id tr) suffix) prop explain))
        where (fn [tr] (str "from each state the search reached at `" (:from tr) "`, the transition " (:id tr)
                            " must reach one at " (pr-str (:to tr)) " that it reached too, and that meets invariant `"
                            (:name inv) "`"))
        over (fn [tr d] (ind/obligation-prop ctx Jw (resolved-sets ctx tr) {:domain d :extra '[js__m]}))]
    {:init (when (seq (J first-step))
             (cert-law ctx inv ":init" (ind/init-prop ctx J)
                       (str "the first step's inputs, with the vars as the target's source gives them, must meet invariant `"
                            (:name inv) "`")))
     :transitions
     (vec (for [tr (ind/transitions ctx)
                :when (claimed (:to tr))
                :let [why (unstated ctx first-step tr)
                      d (when-not why (domain e g tr (= first-step (:to tr)) vs0))]]
            (cond
              why {:tr tr :unstated why}
              (and (= first-step (:from tr)) (not (:inputs (options e))))
              (let [again (filterv #(not= vs0 (zipmap (map (comp keyword str first) (bvars/declared e)) (subvec % 1 (dec (count %))))) d)]
                {:tr tr
                 :laws (cond-> [(law tr "" (if vs0
                                             (ind/obligation-prop ctx J (resolved-sets ctx tr) {:vars vs0})
                                             (ind/obligation-prop ctx J (resolved-sets ctx tr)))
                                     (str "from any input of the first step `" (:from tr) "` that meets invariant `" (:name inv)
                                          "`, the transition " (:id tr) " must reach a state the search reached, that meets it"))]
                         (and vs0 (seq again)) (conj (law tr ".again" (over tr again) (where tr))))})
              :else
              (let [parts (partition-all chunk d)]
                {:tr tr
                 :laws (vec (map-indexed (fn [i part] (law tr (when (< 1 (count parts)) (str "." (inc i))) (over tr part) (where tr)))
                                         parts))}))))}))

;; --- the laws a check runs ------------------------------------------------------------------

(defn- ctx-of [spec-ns e] (assoc (bh/law-ctx e) :spec-ns spec-ns))

(defn spec-laws
  "The laws of spec-ns's e's model check: per invariant the search saw every state for, its
  certificate's laws; [] for a spec that asks for none."
  [spec-ns e _opts]
  (if-not (and (declared? e) (seq (ind/invariants e)))
    []
    (let [g (search spec-ns e)
          ctx (ctx-of spec-ns e)]
      (if (or (:refused g) (bound g) (= :found (get-in g [:termination :kind])))
        []
        (vec (for [inv (ind/invariants e)
                   :let [{:keys [init transitions]} (certificate ctx inv g)]
                   law (concat (when init [init]) (mapcat :laws transitions))]
               law))))))

;; --- a violation's trace, replayed ----------------------------------------------------------

(defn- key-of [{s :step x :value vs :vars}] [s (ms/state-key x) (ms/state-key vs)])

(defn replay-problem
  "Why the run of graph g to state id does not replay: each move, taken again from the state
  before it (an event by the spec's `on`, a step by its code, run again), must give the state
  after it; nil when every move does."
  [spec-ns g id]
  (let [{:keys [m refs]} (ms/machine spec-ns)
        st #(nth (:states g) %)]
    (first (for [[a b] (partition 2 1 ((:chain g) id))
                 :let [{s :step x :value vs :vars} (st a)
                       ms (ms/moves-of m refs brun/default-depth s [x vs])
                       to (when (vector? ms) (set (for [{[s' [x' vs']] :to} ms] [s' (ms/state-key x') (ms/state-key vs')])))]
                 :when (not (contains? to (key-of (st b))))]
             (str "the move from state " a " at `" s "` to state " b " is not one the spec takes again")))))

(defn violation-trace
  "The shortest run of g to state id, as a writ.trace of kind :violation."
  [spec-ns g id meta]
  (trace/trace (merge {:source :model-check :kind :violation :spec (symbol spec-ns) :reachable true
                       :states (count (:states g))}
                      meta)
               (trace/states-of ((:path g) id))
               {:vars (:vars g)}))

;; --- the verdicts ---------------------------------------------------------------------------

(defn- status-of [r] (:status r))

(defn- decided? [r] (contains? #{:proved :evaluated :tested} (status-of r)))

(defn- proved? [r] (contains? #{:proved :evaluated} (status-of r)))

(defn- kernel-checked? [r] (= :kernel-checked (get-in r [:kernel :status])))

(defn- search-summary
  "The verdict of invariant inv the search alone decides: a violation, a bound, a refusal;
  nil when the certificate decides it."
  [spec-ns e g inv]
  (let [found (when (= :found (get-in g [:termination :kind])) (get-in g [:termination :id]))
        at (when found (nth (:states g) found))]
    (cond
      (:refused g) {:verdict :unproved :why (:refused g)}
      (and at (some #{(:name inv)} (broken spec-ns e at)))
      (if-let [why (replay-problem spec-ns g found)]
        {:verdict :unproved :why (str "the search found a state that breaks it, but its run does not replay: " why)}
        {:verdict :violated :trace (violation-trace spec-ns g found {:invariant (:name inv) :replayed true
                                                                     :breaks (select-keys at [:step :value :vars])})})
      at {:verdict :inconclusive :why (str "the search stopped at a state that breaks "
                                           (str/join ", " (map #(str "`" % "`") (broken spec-ns e at))))}
      (bound g) {:verdict :inconclusive :why (:why (bound g)) :bound (:kind (bound g))})))

(defn- threw
  "What law result r threw, \"threw: ..\", or nil: a law that threw (out of memory, say) is
  no evidence R is not closed."
  [r]
  (or (some->> (:error r) (str "threw: "))
      (some (fn [[_ d]] (when (and (string? d) (str/starts-with? d "threw:")) d)) (:detail r))))

(defn- law-problems
  "Why the certificate's law results rs do not prove it, one reason each."
  [rs]
  (let [failed? #(= :failed (status-of %))]
    (concat
      (for [r rs :when (and (failed? r) (not (threw r)))]
        (str (:law r) " fails: R, the states the search reached, is not closed"
             " under the transition, or a state of it breaks the invariant"))
      (for [r rs :when (and (failed? r) (threw r))]
        (str (:law r) " is not decided: it " (str/replace-first (threw r) #"^threw:" "throws:")))
      (for [r rs :when (not (or (decided? r) (failed? r)))]
        (str (:law r) " is not decided")))))

(defn- kernel-verdict
  "The kernel's check of invariant inv's certificate, its laws' results rs, transitions
  ts: the composition, and every law it rests on kernel-checked; or why not."
  [ctx inv ts rs basis blocked]
  (if (seq blocked)
    {:status :not-checked :reason (first blocked)}
    (let [sys (ind/kernel-system (:e ctx) inv {:transitions (mapv #(select-keys % [:tr]) ts)})
          unchecked (concat (remove kernel-checked? rs)
                            (remove #(= :kernel-checked (:kernel %)) (:laws basis)))]
      (cond (not= :kernel-checked (:status sys)) sys
            (seq unchecked)
            (assoc sys :status :not-checked
                   :reason (str "the kernel checks the composition (" (:theorem sys)
                                "), but not every law it rests on: "
                                (str/join ", " (map :law unchecked))))
            :else sys))))

(defn- certificate-summary
  "The verdict of invariant inv from its certificate's law results (by name) and the routing
  basis, and the kernel's, when opts ask for it."
  [ctx inv g by-name basis opts]
  (let [{:keys [init transitions]} (certificate ctx inv g)
        laws (concat (when init [init]) (mapcat :laws transitions))
        rs (map #(get by-name (:name %)) laws)
        ;; from the :inputs given, R is closed, but the runs from the first step's other
        ;; inputs are not searched: what holds is of these runs, not of the spec's
        from-inputs (when (:inputs (options (:e ctx)))
                      [(str "the search started from the :inputs given, not from every input of the first step `"
                            (ffirst (:behaviour-graph (:e ctx))) "`")])
        why (-> (vec (keep :unstated transitions)) (into (law-problems rs)) (into (:unproved basis)))
        capped (into (vec (:capped basis)) from-inputs)
        verdict (cond (seq why) :unproved
                      (and (every? proved? rs) (empty? capped)) :proved
                      :else :tested)
        kernel (when (:kernel opts) (kernel-verdict ctx inv transitions rs basis (concat why from-inputs)))]
    (cond-> {:verdict verdict
             :laws (vec (for [[l r] (map vector laws rs)]
                          {:law (:name l) :status (status-of r) :kernel (get-in r [:kernel :status])}))
             :routing (select-keys basis [:laws :capped])
             :capped capped}
      (seq why) (assoc :why (str/join "; " why))
      kernel (assoc :kernel kernel))))

(defn- verdict-text
  [{:keys [invariant verdict why laws kernel capped trace states]}]
  (str "  invariant `" invariant "`: "
       (case verdict
         :proved (str "holds in each of the " states " states the runs reach; the " (count laws)
                      " laws of its certificate proved")
         :tested (str "holds in each of the " states " states the runs reach; the " (count laws)
                      " laws of its certificate hold")
         :violated (str "broken by a run of " (count (filter #(= :step (:kind %)) (:states trace)))
                        " states: " (trace/show trace))
         :inconclusive (str "inconclusive: " why)
         :unproved (str "unproved: " why))
       (when (and (= :tested verdict) (seq capped))
         (str "\n    at most tested: " (str/join "; " capped)))
       (when kernel
         (str "\n    kernel: " (if (= :kernel-checked (:status kernel))
                                 (str "holds% checked (" (:theorem kernel) ")")
                                 (str "not checked, " (:reason kernel)))))))

(defn results-with
  "The model check of spec-ns's e from the check's results: {:summaries [per invariant]
  :states n :stats .. :termination .. :deadlocks [trace ..]}, each summary with its :text."
  [spec-ns e results opts]
  (let [ctx (ctx-of spec-ns e)
        g (search spec-ns e)
        by-name (into {} (map (juxt :law identity) results))
        basis (ind/routing-basis ctx results)
        sums (vec (for [inv (ind/invariants e)
                        :let [s (merge {:invariant (:name inv) :states (count (:states g))}
                                       (or (search-summary spec-ns e g inv)
                                           (certificate-summary ctx inv g by-name basis opts)))]]
                    (assoc s :text (verdict-text s))))]
    (cond-> {:summaries sums}
      (not (:refused g))
      (assoc :states (count (:states g)) :termination (:termination g)
             :stats (:stats g) :constrained (:constrained g)
             :deadlocks (vec (for [id (:deadlocks g)]
                               (violation-trace spec-ns g id {:kind :deadlock :deadlock (:step (nth (:states g) id))})))))))
