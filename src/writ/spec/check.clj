(ns writ.spec.check
  "`check`: a spec against its target, from the static rules through the
  laws, proofs and adequacy to the report."
  (:require [clojure.edn :as edn]
            [writ.arity :as arity]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.book :as book]
            [writ.bundle :as bundle]
            [writ.evidence :as evidence]
            [writ.hash :as hash]
            [writ.spec.generated :as generated]
            [writ.law :as lw]
            [writ.spec.surface :refer [*unprobed* check-level! defn-parts fail! registry source-url]]
            [writ.spec.prop :refer [desugar eliminate-exists head? plain quant? try-prove]]
            [writ.spec.gen :refer [*parallel* par-map type->gen]]
            [writ.spec.check-scope :as scope]
            [writ.spec.env-graph :as env]
            [writ.spec.laws :refer [calls-target? eval-in evaluator leading-foralls proof-own qualify test-law]]
            [writ.spec.static :refer [erase-data record-ctors refines-of static-check]]
            [writ.spec.outcomes :refer [unsaid]]
            [writ.spec.effects :refer [check-effects]]
            [writ.spec.fakes :refer [check-shell-with-evidence validate-shell-law-names!]]
            [writ.spec.recorded :refer [check-recorded]]
            [writ.spec.values :refer [check-runners]]
            [writ.spec.adequacy :refer [*named-only* *target-originals* adequacy mutants named-wrong]]
            [writ.spec.calls :refer [check-calls check-flows check-machine machine-prop reachable]]
            [writ.spec.graph :refer [default-depth graph-edges graph-flow-errors
             graph-rule-errors graph-runs graph-start-errors guard-draws
             invariant-errors vacuous-invariants]]
            [writ.spec.plan :refer [tenv-of]]
            [writ.spec.fit :refer [code-seeds compared-fields field-literals type-env-of]]
            [writ.spec.instrument :refer [component-laws entry unwrap! unwritten? wrap!]]
            [writ.spec.report :refer [format-report]]
            [writ.spec.model-check :as model-check]
            [writ.spec.prove :refer [*using* ambiguous-names erase-law proof-coverage prove-laws
             require-evidence spit-whole! step-fns validate-law-names! writ-version]]
            [writ.spec.obligations :refer [assumption-results assumption-weakenings
             assumptions-used-weakenings contradictions law-weakenings obligation-status
             obligation-weakenings obligations* question-weakenings record-of weakening-text
             written-weakenings]]
            [writ.spec.trials :refer [more-trials vet]]
            [writ.spec.behaviour :as behaviour]
            [writ.spec.behaviour-induction :as induction]
            [writ.spec.liveness :as liveness]
            [writ.spec.liveness-rank :as liveness-rank]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-reading :as breading]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.probe :refer [component-reach coverage-notes install-check-probes probe-tie-sorts
             tie-flips tie-trials with-coverage-notes]]))

(declare check prover-inputs)

(defn- uses-tenv
  "The types of the specs deps, which a spec that uses them may name."
  [deps]
  (into {} (map #(type-env-of (get @registry %) %)) deps))

(defn- built-on-opts
  "The options of the check of spec dep, which the spec checked under opts
  builds on. Asking this check for :kernel asks dep for proof, unless dep
  asks for :kernel itself; then its check runs the kernel, as on its own,
  but where opts say :kernel false."
  [dep opts]
  (-> (select-keys opts [:cache :cache-dir :seed :fuel :require])
      (cond-> (and (= :kernel (:require opts)) (not= :kernel (:require (get @registry dep))))
        (assoc :require :proved)
        (false? (:kernel opts)) (assoc :kernel false))
      ;; what this spec's laws reach in the component is noted by this check
      (assoc :adequacy false :coverage false)))

(defn- imports-of
  "What spec-ns imports from the specs its :uses names: {:lemmas [{:name
  :prop}] :tenv :report [{:spec :imported :skipped}]}.  Each is checked
  (from its cache when that holds); a law of one that is proved is a
  lemma here, erased and qualified as it was there, and one only tested
  is not."
  [spec-ns e opts]
  (let [deps (:uses e)]
    (when (some #(contains? (conj *using* spec-ns) %) deps)
      (fail! "`" spec-ns "` uses " (pr-str (vec (filter #(contains? (conj *using* spec-ns) %) deps)))
             ", which uses it back: specs may not use each other in a cycle"))
    (reduce (fn [acc dep]
              (let [r (binding [*using* (conj *using* spec-ns)]
                        (check dep (built-on-opts dep opts)))
                    proved (:writ.spec/proved-props r)
                    ;; a law that holds but is closed, or only witnessed, has
                    ;; nothing to instantiate: only an unproved forall is missed
                    skipped (vec (for [l (:laws r) :when (contains? #{:tested :unproved :failed} (:status l))]
                                   [(:law l) (or (:unproved l) (name (:status l)))]))]
                (-> acc
                    (update :lemmas into proved)
                    (update :tenv merge (uses-tenv [dep]))
                    (update :evidence into (when-let [ev (:writ.spec/proof-evidence r)] [ev]))
                    (update :report conj {:spec dep :imported (count proved) :skipped skipped})
                    ;; what is built on a component that fails its own spec stands on nothing
                    (cond-> (not (:ok r))
                      (update :failed conj
                              (str "the spec builds on " dep ", which fails its own check; fix it first:\n"
                                   (str/join "\n" (map #(str "    " %) (str/split-lines (str (:message r)))))))))))
            {:lemmas [] :tenv {} :evidence [] :report []}
            deps)))

(defn- interfaces-of
  "What spec-ns's laws rely on of the nested specs its behaviour graph
  composes over (each law's :relies): each such spec is checked, as one
  its :uses names is, and the laws resting on its interface are listed.
  {:report [{:spec :target :ok :interface [[law status]] :laws [law]}]
  :failed [msg] :evidence [bundle]}: a nested spec that fails its own
  check leaves the laws that rest on its interface standing on nothing, so
  this spec fails too. :evidence is each nested check's proof bundle, which
  this spec's bundle carries."
  [spec-ns laws opts]
  (reduce (fn [acc t]
            (let [[ins] (bgraph/spec-of t)
                  r (when (and ins (not (contains? (conj *using* spec-ns) ins)))
                      (binding [*using* (conj *using* spec-ns)]
                        (check ins (built-on-opts ins opts))))
                  relying (vec (sort-by str (map :name (filter #(contains? (:relies %) t) laws))))]
              (if-not r
                acc
                (-> acc
                    (update :evidence into (when-let [ev (:writ.spec/proof-evidence r)] [ev]))
                    (update :report conj
                            {:spec ins :target t :ok (boolean (:ok r)) :laws relying
                             :interface (vec (for [l (:laws r) :when (str/ends-with? (str (:law l)) ":out")]
                                               [(:law l) (:status l)]))})
                    (cond-> (not (:ok r))
                      (update :failed conj
                              (str "the spec relies on the interface of " t ", which " ins
                                   " checks, and that check fails, so what rests on it ("
                                   (str/join ", " relying) ") stands on nothing; fix it first:\n"
                                   (str/join "\n" (map #(str "    " %) (str/split-lines (str (:message r))))))))))))
          {:report [] :failed [] :evidence []}
          (sort-by str (distinct (mapcat :relies laws)))))

(defn- nested-specs
  "The nested specs whose interfaces spec-ns's laws rely on that a check
  of it checks (interfaces-of), those not already being checked, each
  [{:spec :laws}] with the laws that rest on it."
  [spec-ns laws]
  (vec (for [[ins ts] (group-by (comp first bgraph/spec-of)
                                (sort-by str (distinct (mapcat :relies laws))))
             :when (and ins (not (contains? (conj *using* spec-ns) ins)))]
         {:spec ins
          :laws (vec (sort-by str (map :name (filter #(some (set ts) (:relies %)) laws))))})))

(defn- as-record
  "A record from what `attest` is given: a record, a path to one, or a
  spec namespace, checked afresh so its record says what is true now."
  [x]
  (cond
    (map? x) x
    (string? x) (edn/read-string (slurp x))
    ;; a check that stops at its static rules checks no law
    (symbol? x) (or (:writ.spec/record (check x {}))
                    {:spec x :ok false :laws [] :questions [] :obligations []})
    :else (fail! "`attest` compares records: a record, a path to one, or a spec namespace, had "
                 (pr-str x))))

(defn attest
  "Compare an earlier record of a spec with a later one: {:ok :weakened
  [...]}.  Each argument is a record, a path to one (as check :record
  writes it) or a spec namespace, checked afresh -- never a report taken
  on trust.  The later spec is weaker when a law is gone (:removed) or
  written differently (:restated), needs less evidence than it did
  (:require-lowered) or has less (:evidence-dropped), when another
  obligation is gone, when a blocking question stopped being one
  (:no-longer-blocking), when it assumes something it did not, or assumes
  it differently (an :assumption or :fn :added or :restated), or when
  what passed then fails now (:claimed-pass).  Changing the code is not weakening the spec; a
  restated law the spec's owner agreed to is accepted by taking a new
  record."
  [old new]
  (let [old (as-record old)
        new (as-record new)
        now (into {} (map (juxt :law identity)) (:laws new))
        law-ids (set (map #(str "law." (:law %)) (concat (:laws old) (:laws new))))
        profiled? (fn [record]
                    (every? #(contains? % :assumptions-used) (:laws record)))
        profiles? (and (profiled? old) (profiled? new))
        weakened
        (vec (concat
               (when (and (:ok old) (not (:ok new)))
                 [{:what :claimed-pass
                   :why "the earlier record passed, but the check fails now"}])
               (law-weakenings old now)
               (when profiles?
                 (assumptions-used-weakenings old now))
               (obligation-weakenings old new law-ids)
               ;; every proof rests on what the spec assumes: more of it, or
               ;; other of it, is a weaker spec
               (assumption-weakenings old new profiles?)
               (question-weakenings old new)
               ;; a signature or a refinement gone, or written otherwise:
               ;; looser, as far as writ can tell, until its owner agrees
               (written-weakenings old new)))]
    {:ok (empty? weakened) :weakened weakened}))

(declare check*)

(declare check-in-scope)

(defn check
  "Check a spec namespace against its target (or opts :target).  Returns a
  report map; :ok says whether everything held and :message explains any
  failure.  opts: :target, :trials (test.check runs per law, default 100),
  :seed (default random; each law's report carries the one it used) and
  :max-size (the largest generated size, default 50), :adequacy (false
  skips the gap check; :mutants adds mutants of each fn's source to its
  stand-ins), :prove (false skips the prover), :fuel (the
  rewrites the prover may make on one attempt, default 20000) and :require
  (:kernel, :total, :proved or :tested, in place of the spec's own; :kernel
  runs writ's kernel unless :kernel is false), :prover (knobs of
  the prover over writ.prove/default-config, for a bench to try) and
  :profile (true attaches each symbolic law's quantified-instantiation profile
  and its bounded text summary), :explain (true
  gives each law the prover tried its :attempts, and the report the
  goals a tested law's proof got stuck on) and :parallel (false runs the
  laws one at a time, on the calling thread). :depth caps the steps a run
  of a behaviour graph walks, over the spec's own. :bundle is a path to write
  replayable proof evidence to; writ.bundle/verify loads the spec, holds
  the bundle to the laws a check of it runs, and replays it without
  searching. :kernel (true, or {:max-heartbeats n}, the
  budget each law, or composition, may spend, counted in the kernel's and the
  meta layer's heartbeats so its verdict is the same on any machine, default
  writ.lean.config/*max-heartbeats*; :timeout-ms n, a wall-clock safety stop,
  default 600000; and :attempt :proved to take only the proved laws) also takes each law writ proved or tested to
  writ's Lean kernel: the law becomes a theorem about writ's model of
  Clojure, proved by the model's script and checked by writ.kernel, and
  each law's :kernel says :kernel-checked or :not-checked with a :reason;
  the checked theorems go to a kernel evidence file next to the bundle
  (<bundle>.kernel.edn), which the bundle names by its sha256, for
  writ.bundle/verify to check again. It changes no law's :status (a tested
  law the kernel checks is still :tested) and nothing :require asks.
  :search ({:max-heartbeats n :timeout-ms n}) is the budget each law's
  searches of a behaviour graph's states share (writ.spec.state-search's
  max-heartbeats and timeout-ms by default): a search past it is open, and
  the law falls back to sampled runs, as past the most states a search keeps.
  :synthesize (true, or {:frames n}) searches a behaviour spec for a
  strengthening of each invariant not inductive on its own and a rank for
  each temporal property without one (writ.spec.synthesis), and checks the
  spec with what it finds as if the spec gave it; each summary's
  :synthesized says what was found."
  ([spec-ns] (check spec-ns {}))
  ([spec-ns opts]
   ;; the check's searches are kept in a scope of its own, dropped when it returns
   (scope/within
    (scope/with-samples (:seed opts) #(check-in-scope spec-ns opts)))))

(defn- check-in-scope
  [spec-ns opts]
  (binding [*parallel* (and *parallel* (not (false? (:parallel opts))))]
    (require spec-ns)
    (let [target (or (:target opts) (:target (get @registry spec-ns)))]
      (if (unwritten? target)
        (vet spec-ns opts)
        ;; the code's tests noted while its laws run: a test that only ever
        ;; went one way is a case no law tries
        (let [_ (require target)
              ;; the target, and each component it builds on: what this spec's
              ;; laws never make a component do is a case of the workflow too
              comps (keep #(do (require %) (:target (get @registry %))) (:uses (get @registry spec-ns)))
              probes (install-check-probes target comps opts)]
          (try
            (let [r (binding [*target-originals* (into {} (mapcat :restore probes))]
                      (check* spec-ns (assoc opts :writ.spec/tie-sorts (probe-tie-sorts probes target))))
                  reached (delay (component-reach target comps))]
              (with-coverage-notes r (coverage-notes probes target reached r)))
            (finally
              (doseq [p probes, [v f] (:restore p)] (alter-var-root v (constantly f))))))))))

(defn- check-opts!
  "Fail on a :record or :bundle in opts that is not a path."
  [opts]
  (when (and (contains? opts :record) (not (string? (:record opts))))
    (fail! "`check` :record is a path to write the report to, had: " (pr-str (:record opts))))
  (when (and (contains? opts :bundle) (not (string? (:bundle opts))))
    (fail! "`check` :bundle is a path to write replayable proof evidence to, had: " (pr-str (:bundle opts)))))

(defn- check-clock
  "A check's clock: :timed runs (f) as phase k and adds its time, and
  :timings gives each phase's time, in ms, and the total so far, for the
  report's :timings."
  []
  (let [t0 (System/nanoTime)
        clock (atom (zipmap [:static :tests :prover :more-trials :adequacy :graphs] (repeat 0)))]
    {:timed (fn [k f] (let [t (System/nanoTime)]
                        (try (f) (finally (swap! clock update k (fnil + 0) (quot (- (System/nanoTime) t) 1000000))))))
     :timings #(assoc @clock :total (quot (- (System/nanoTime) t0) 1000000))}))

(defn- with-graph-errors
  "Static result st, failed with what is wrong with e's behaviour graph,
  the outcomes its steps' code returns and the routing between them;
  else with :open-outcomes, the steps whose outcomes the code does not
  show, and :router, the driver fn that routes the graph."
  [st e spec-ns]
  (let [{:keys [errors open routing]} (when (and (:ok st) (:behaviour-graph e))
                                        (breading/code-reading e (set (keys (:defns st))) spec-ns))]
    (cond (seq errors) {:ok false :error (str/join "\n" errors)}
          :else (cond-> st
                  (seq open) (assoc :open-outcomes open)
                  (contains? #{:driver :graph} (:kind routing)) (assoc :router (:fn routing))))))

(defn- step-fn?
  "Is defn nm, or the fn it is an arity of, a step of e's behaviour graph,
  or one of the fns a step is mapped to?  A step needs no ann: the graph
  says what it does."
  [spec-ns e nm]
  (let [f (or (first (arity/split-name nm)) nm)]
    (or (contains? (bgraph/step-fns e) f)
        ;; a fn an event's guard, effect or set calls: the `on` says what it does
        (contains? (set (map (comp symbol name) (env/target-fns spec-ns e))) f)
        ;; a fn a `step` form says does a step, alone or in turn with others
        (some #(contains? (set %) f) (vals (bgraph/step-maps e))))))

(defn- spec-start
  "The spec's entry, as a check of spec-ns with opts reads it, its laws,
  lemmas first, and its static check, timed by timed."
  [spec-ns opts timed]
  (let [e (entry spec-ns (:target opts) (:proof opts))
        proof-e (:writ.spec/proof e)]
    {:e e :target (:target e) :anns (:anns e) :data (:data e) :proof-e proof-e
     :lemma-names (set (map :name (:lemmas proof-e)))
     ;; lemmas first, so a law proved after them may cite them
     :laws (into (mapv #(assoc % :kind :lemma :lemma true) (:lemmas proof-e)) (:laws e))
     :static (timed :static #(if-let [errs (seq (bvars/declaration-errors spec-ns e))]
                               ;; the vars first: an undeclared one reads as effect code
                               {:ok false :error (str/join "\n" errs)}
                               (with-graph-errors (static-check e) e spec-ns)))}))

(defn- check-start
  "The state a check of spec-ns starts from: its clock, the spec's entry,
  its laws, lemmas first, and its static check, with the report's :base."
  [spec-ns opts]
  (let [{:keys [trials seed max-size] :or {trials 100 max-size 50}} opts
        {:keys [timed] :as clock} (check-clock)
        {:keys [e target anns data proof-e lemma-names laws static]} (spec-start spec-ns opts timed)
        ambiguous (when (:ok static) (ambiguous-names e spec-ns))
        base (cond-> {:spec spec-ns :target target
                      :open-outcomes (vec (:open-outcomes static))
                      :behaviour-notes (if (and (:ok static) (:behaviour-graph e)) (behaviour/reach-notes e) [])
                      :static (if (:ok static) {:ok true} (dissoc static :open-outcomes))
                      :unspecified (vec (sort (for [[nm private?] (:defns static)
                                                     :when (and (not private?) (not (contains? anns nm))
                                                                (not (step-fn? spec-ns e nm))
                                                                (not= nm (:router static)))]
                                                 nm)))}
               (seq ambiguous) (assoc :ambiguous (mapv :name ambiguous) :writ.spec/ambiguous ambiguous))]
    (assoc clock :spec-ns spec-ns :opts opts :trials trials :seed seed :max-size max-size
           :e e :target target :anns anns :data data :proof-e proof-e :lemma-names lemma-names
           :laws laws :static static :ambiguous ambiguous :base base)))

(defn- static-failure-report
  "The report of a check that stops at its static rules or an ambiguous
  name: it checks no law."
  [{:keys [base timings]}]
  (let [r (assoc base :ok false :laws [] :gaps [] :calls [] :flows [] :machines [] :graphs [])]
    (assoc r :message (format-report r) :timings (timings))))

(defn- all-laws
  "Every law a check runs: the deferred termination laws, then laws, the
  spec's ensures, its components' laws and its graphs' obligations."
  [spec-ns e deferred laws refs opts]
  (-> (vec deferred)
      (into (vec laws))
      (into (generated/spec-laws e))
      (into (component-laws e))
      (into (generated/graph-laws e refs))
      (into (behaviour/behaviour-laws spec-ns e opts))
      ;; a spec that asks for a model check proves its invariants by the reachable set
      (into (if (model-check/declared? e)
              (model-check/spec-laws spec-ns e opts)
              (induction/spec-laws spec-ns e opts)))
      (into (liveness-rank/spec-laws spec-ns e opts))))

(defn- numeric-fns-of
  "The fns anns signs as giving a number."
  [anns]
  (into #{} (keep (fn [[k s]] (when (contains? '#{Nat Int Float Double}
                                               (plain (:ret s)))
                                k)))
        anns))

(defn- check-seeds
  "The values the target's code tests, with the keys the spec's own
  helpers test, which a law about an unwritten target, or one that names
  a case, is about too."
  [target spec-ns]
  (let [spec-forms (try (book/read-forms (source-url spec-ns)) (catch Throwable _ nil))]
    (-> (code-seeds target)
        (update :writ.spec/fields #(merge-with into (field-literals spec-forms) %))
        (update :writ.spec/compares #(merge-with into (compared-fields spec-forms) %)))))

(defn- spec-helpers
  "The spec's own one-expression fns, which an exists over an integer's
  bounds is read through: name -> [params body]."
  [spec-ns publics]
  (into {} (for [f (book/read-forms (source-url spec-ns))
                 :when (and (seq? f) (contains? '#{defn defn-} (first f)))
                 :let [{:keys [name params body]} (defn-parts f)]
                 :when (and (vector? params) (not-any? #{'&} params)
                            (every? symbol? params) (= 1 (count body))
                            (not (contains? publics name)))]
             [name [params (first body)]])))

(defn- reserved-law-names!
  "Fail on a law or lemma of the spec's own that takes the name of a law
  writ generates for one of its signed fns, or any fn's totality law
  name, f:total, which a proof takes as f's totality."
  [e laws]
  (doseq [{:keys [name]} laws
          :when (or (generated/generated-name? e name)
                    (re-matches #".+:total" (str name)))]
    (fail! "law `" name "` takes the name of a law writ generates; name it otherwise")))

(declare qualified-prop)

(defn- define-law-fns!
  "Define the fns the laws of st call that writ makes for them (a law's :defs {sym form}:
  a model check's obligation of a transition), each form read as the laws are, its names
  qualified, so that the law runs it and writ's model translates it."
  [{:keys [laws spec-ns] :as st}]
  (model-check/define-law-fns! laws spec-ns #(qualified-prop st {:prop %}) #(eval-in spec-ns %)))

(defn- law-env
  "State st with every law a check runs, its deferred termination laws,
  and the names the laws' propositions are read with."
  [{:keys [e spec-ns target proof-e static laws opts] :as st}]
  (let [refs (refines-of e)
        deferred (generated/termination-laws e static)
        laws (all-laws spec-ns e deferred laws refs opts)
        _ (validate-law-names! laws)
        _ (validate-shell-law-names! (:shell-laws e))
        _ (reserved-law-names! e (into (vec (:lemmas proof-e)) (:laws e)))
        publics (set (keys (ns-publics (the-ns target))))]
    (doto (assoc st :refs refs :deferred deferred :laws laws :publics publics
                 :interns (set (keys (ns-interns (the-ns spec-ns))))
                 :proof-own* (proof-own (:ns proof-e))
                 :helpers (spec-helpers spec-ns publics))
      define-law-fns!)))

(defn- with-check-env
  "State st with what the laws are run in: the types, every law, the
  names they may call and the context their trials draw in."
  [{:keys [e spec-ns target anns data proof-e] :as st}]
  (let [{:keys [deferred publics interns] :as st} (law-env st)
        tenv (type-env-of e spec-ns)
        ;; decreases-via's hint for each of its fn's laws; a law's own
        ;; hint, by its generated name, wins
        deferred-hints (into {} (for [{:keys [name fn]} deferred
                                      :let [h (get-in proof-e [:decreases-via fn])]
                                      :when h]
                                  [name h]))
        seeds (check-seeds target spec-ns)
        ctx {:ev (evaluator spec-ns) :tenv (assoc tenv :writ.spec/seeds seeds)
             ;; the values drawn with a fixed seed, made once a check
             :draws (atom {})
             ;; the budget each law's searches of a behaviour graph share
             :search (get-in st [:opts :search])}]
    (assoc st :tenv tenv :data-tenv (tenv-of data) :deferred-hints deferred-hints
           :opaque (into (set publics) interns) :numeric-fns (numeric-fns-of anns) :ctx ctx)))

(defn- with-run
  "Result r of a law about the runs of a behaviour graph, run-of its
  spec and depth: when it fails, the run its counterexample takes, a
  writ.trace (:run), in place of the law's own terms."
  [r {:keys [spec depth pattern temporal]}]
  (let [x (some (fn [[k v]] (when (= "in" (str k)) v)) (:counterexample r))]
    (cond
      (not (and (= :failed (:status r)) x spec)) r
      ;; a temporal property's violation is the fair lasso the search found (writ.spec.liveness)
      temporal (if-let [t (liveness/lasso-trace spec temporal x depth)]
                 (-> r (assoc :run (update t :meta assoc :law (:law r))) (dissoc :detail))
                 r)
      :else (-> r (assoc :run (update (brun/run-trace spec x depth pattern) :meta assoc
                                      :kind :counterexample :law (:law r)))
                (dissoc :detail)))))

(defn- law-tested
  "Law's trials, qp its proposition qualified, with its explicit `:kind` and
  metadata carried."
  [{:keys [ctx trials seed max-size]}
   {:keys [name explain graph total totality lemma step-of witness guard-law example termination shown relies run-of spec-fact certificate vacuous-ok] f :fn :as law} qp]
  (let [kind (evidence/law-kind law)
        tot? (evidence/totality? law)
        term? (evidence/termination? law)]
    (cond-> (let [t (System/nanoTime)
                  cut-offs (atom [])
                  ;; a law whose walk of a behaviour graph was cut off
                  ;; is neither passed nor failed
                  r (binding [*unprobed* tot?
                              brun/*cut-offs* cut-offs]
                      (brun/inconclusive
                        (test-law ctx {:name name :prop qp :witness witness :termination term?}
                                  {:trials trials :seed seed :max-size max-size})
                        @cut-offs))
                  ;; a termination law, or an obligation a hypothesis no input meets
                  ;; proves (a transition the region never takes), is not refuted by
                  ;; trials that never meet it: the prover decides it
                  r (if (and (or term? vacuous-ok) (:no-hypothesis r))
                      (-> r
                          (assoc :status :tested :held 0 :unreachable-path true)
                          (dissoc :no-hypothesis :counterexample :detail :error))
                      r)]
              (assoc r :kind kind :prop qp :test-ms (quot (- (System/nanoTime) t) 1000000)))
      explain (assoc :explain explain)
      run-of (with-run run-of)
      shown (assoc :shown shown)
      (seq relies) (assoc :relies (vec (sort-by str relies)))
      graph (assoc :graph graph)
      step-of (assoc :step-of step-of)
      guard-law (assoc :guard-law true)
      ;; a model check's certificate law, decided by running it over the states it names
      certificate (assoc :certificate true)
      spec-fact (assoc :spec-fact true)
      vacuous-ok (assoc :vacuous-ok true)
      termination (assoc :termination true)
      example (assoc :example example)
      total (assoc :total true)
      totality (assoc :totality true :fn f)
      lemma (assoc :lemma true))))

(defn- qualified-prop
  "Law's proposition as a check runs and proves it: read through the
  spec's helpers, its names qualified."
  [{:keys [helpers publics interns target spec-ns proof-own*]} {:keys [prop lemma]}]
  (qualify (eliminate-exists (desugar prop) helpers) #{} publics interns target spec-ns
           (if lemma proof-own* {})))

(defn- checked-law
  "What law came to: vacuous when it calls no fn of the target or holds
  of any code, else its trials."
  [{:keys [helpers target data-tenv opaque numeric-fns] :as st}
   {:keys [name prop] :as law}]
  (let [kind (evidence/law-kind law)
        p (eliminate-exists (desugar prop) helpers)
        own? (evidence/own-law? law)]
    (try
      (lw/check-prop-shape! p)
      (let [qp (qualified-prop st law)]
        ;; a lemma is proof, not contract: one about
        ;; clojure.core alone is a fact the proof uses
        (cond
          ;; a guard's own laws are about the spec's
          ;; test, not the code: that some value passes it
          (and (not own?) (not (calls-target? qp target)))
          {:law name :kind kind :status :vacuous
           :why (str "it calls no fn of " target)}

          (and (not own?) (try-prove p data-tenv opaque numeric-fns))
          {:law name :kind kind :status :vacuous
           :why (str "writ.norm proves it without looking at the "
                     "implementation, so any code satisfies it")}

          ;; a fn that may not terminate is not run (termination-first)
          (and (:not-run st) (or (evidence/totality? law) (calls-target? qp target)))
          {:law name :kind kind :status :failed :counterexample {} :detail [] :error (:not-run st)}

          :else
          (law-tested st law qp)))
      ;; a law that cannot be run (a malformed
      ;; proposition, a type with no generator)
      ;; fails with the reason, not the whole check
      (catch Throwable ex
        {:law name :kind kind :status :failed :counterexample {} :detail []
         :error (or (ex-message ex) (str ex))}))))

(defn- source-roots
  "The namespaces a check of spec entry e (spec-ns's) loads that are not
  writ's own: the spec, its target and proof namespace, the specs it
  uses and the nested specs its laws rely on, and their targets. Each
  one's project requires come with it (writ.bundle/loaded-sources)."
  [e spec-ns laws]
  (let [nested (distinct (mapcat :relies laws))
        specs (concat [spec-ns] (:uses e) (keep #(first (bgraph/spec-of %)) nested))]
    (vec (distinct (remove nil? (concat [(:target e) (:ns (:writ.spec/proof e))]
                                        nested specs
                                        (map #(:target (get @registry %)) specs)))))))

(defn law-statements
  "Every law a check of spec-ns with opts (:target, :proof, :depth) runs,
  made as the check makes them, for writ.bundle/verify to hold a bundle's
  laws to: {:ok true :e e :refs refs :deferred #{name} :loops {fn loop}
  :laws [{:name :qp …}]}, :qp the law's proposition as the check runs it
  (nil for one that cannot be read, which is never proved), :loops each
  loop as the static check certified it; or {:ok false :error k :detail
  d} when the spec does not pass its static check. Loads the spec and
  its target; runs no law."
  [spec-ns opts]
  (let [st (assoc (spec-start spec-ns opts (fn [_ f] (f))) :spec-ns spec-ns :opts opts)]
    (if-not (:ok (:static st))
      {:ok false :error :static-check-failed :detail {:message (:error (:static st))}}
      (let [{:keys [e publics interns target] :as st} (with-check-env st)]
        {:ok true :e e :refs (:refs st) :target target
         ;; what the spec may assume: each fn's signature, and each
         ;; assumption law as the check states it to the prover
         :assumes (:assumes e)
         :assumptions (into {} (for [{:keys [name prop]} (:assumptions e)]
                                 [name (try (qualify (desugar prop) #{} publics interns target spec-ns)
                                            (catch Throwable _ nil))]))
         :roots (source-roots (:e st) spec-ns (:laws st))
         ;; the nested specs a check of it checks, whose bundles its own carries
         :nested (nested-specs spec-ns (:laws st))
         ;; the assumptions of {:sigs :lemmas} checked again as the check
         ;; checks them, the laws' trials run with trials {:trials
         ;; :max-size :seeds {name seed}}
         :assumption-results
         (fn [{:keys [sigs lemmas]} trials]
           (let [named (set (map :name lemmas))
                 e* (assoc e :assumes (select-keys (:assumes e) (keys sigs))
                           :assumptions (filterv #(contains? named (:name %)) (:assumptions e)))
                 wrapped (wrap! e)]
             (try (assumption-results e* (:ctx st) publics interns target spec-ns
                                      (select-keys trials [:trials :max-size :seeds]))
                  (finally (unwrap! wrapped)))))
         :deferred (into {} (map (juxt :name :fn)) (:deferred st))
         :loops (get-in st [:static :loop-evidence])
         ;; what the kernel's certificates of a model check certify, for a bundle's kernel
         ;; evidence to be held to
         :certificates (into (model-check/certificate-shapes spec-ns e)
                             ((requiring-resolve 'writ.spec.action-model/certificate-shapes) spec-ns e))
         :shell-laws (mapv :name (:shell-laws e))
         ;; what the prover is given, for the laws' replay arguments (replay-args)
         :prover-in (assoc (prover-inputs st (uses-tenv (:uses e)))
                           :opts {:cache false
                                  :writ.spec/proof-ns (:ns (:proof-e st))
                                  :writ.spec/components (:writ.spec/components e)
                                  :writ.spec/uses (:uses e)})
         :laws (mapv (fn [l]
                       (assoc (select-keys l [:name :lemma :termination :totality :total :fn :opts :relies])
                              :kind (evidence/law-kind l)
                              :qp (try (qualified-prop st l) (catch Throwable _ nil))))
                     (:laws st))}))))

(defn- termination-first
  "The laws' results, the generated termination laws tried first: they
  never run the target, and once one fails on a value, a law that does
  run the target could run it forever (a loop does not run out of
  stack), so those are not run."
  [st laws]
  (let [term? evidence/termination?
        firsts (par-map (fn [law] (checked-law st law)) (filter term? laws))
        diverging (vec (for [[law r] (map vector (filter term? laws) firsts)
                             :when (= :failed (:status r))]
                         [(:fn law) (:name law)]))
        st (cond-> st
             (seq diverging)
             (assoc :not-run (str "not run: " (str/join ", " (for [[f n] diverging]
                                                               (str "`" f "` may not terminate (law `" n "` fails)")))
                                  "; running the target could hang")))
        rest-results (par-map (fn [law] (checked-law st law)) (remove term? laws))
        by-name (into {} (map (fn [r] [(:law r) r]) (concat firsts rest-results)))]
    ;; in the laws' own order
    (mapv #(get by-name (:name %)) laws)))

(defn- with-law-results
  "State st with what the assumptions and the laws came to, run while
  the assumed fns are wrapped."
  [{:keys [e ctx publics interns target spec-ns trials seed max-size timed laws] :as st}]
  (let [;; only what this check wrapped is unwrapped after it, so a
        ;; caller's own instrument stays in place
        wrapped (wrap! e)
        assumed (timed :tests
                       #(try (assumption-results e ctx publics interns target spec-ns
                                                 {:trials trials :seed seed :max-size max-size})
                             (catch Throwable ex (unwrap! wrapped) (throw ex))))
        results (timed :tests #(try
                                 (termination-first st laws)
                                 (finally (unwrap! wrapped))))]
    (assoc st :assumed assumed :results results)))

(defn- prover-opts
  "The check's opts, with what the prover is given: hints, the proof
  namespace, what the static check and imports proved, and what held of
  the assumptions."
  [{:keys [opts deferred-hints proof-e static e assumed]} imports]
  (assoc opts :writ.spec/hints (merge deferred-hints (:hints proof-e)) :writ.spec/proof-ns (:ns proof-e)
         :writ.spec/loop-proofs (:loop-proofs static)
         :writ.spec/loop-evidence (:loop-evidence static)
         :writ.spec/components (:writ.spec/components e)
         :writ.spec/uses (:uses e)
         :writ.spec/imports (:lemmas imports)
         :writ.spec/import-evidence (:evidence imports)
         ;; what held is given to the prover
         :writ.spec/assumed {:sigs (into {} (for [{f :fn sig :sig st :status} assumed
                                         :when (and f (= :held st))]
                                     [f sig]))
                    :lemmas (vec (for [{a :assumption p :prop st :status} assumed
                                       :when (and a (= :held st))]
                                   {:name a :prop p}))}))

(defn- prover-inputs
  "What prove-laws is given of check state st, but the results, the opts
  and the trials' context, with uses-tenv the types of the specs it uses."
  [{:keys [e spec-ns target data refs anns writ-version]} uses-tenv]
  {:target target :spec-ns spec-ns :writ-version writ-version
   ;; a refined field is read as its base type: the
   ;; prover knows no refinement by name
   :tenv (merge uses-tenv (tenv-of (mapv (fn [d] (erase-data d refs)) data)))
   :anns anns :refs refs
   ;; each signed fn's :requires, which a call
   ;; taken at its totality must meet
   :requires (into {} (for [[f c] (:contracts e)
                            :when (:requires c)]
                        [f (:requires c)]))})

(defn- with-proof-run
  "State st with the evidence level it holds the laws to, its imports,
  and the prover's run over the results."
  [{:keys [opts e lemma-names results spec-ns ctx timed laws] :as st}]
  (let [level (or (:require opts) (:require e) :tested)
        _ (check-level! "`check`" level)
        results (mapv #(cond-> % (contains? lemma-names (:law %)) (assoc :kind :lemma :lemma true)) results)
        imports (imports-of spec-ns e opts)
        proof-run (timed :prover #(prove-laws (assoc (prover-inputs st (:tenv imports))
                                                     :results results :opts (prover-opts st imports)
                                                     :ctx ctx)))]
    (assoc st :level level :results results :imports imports :proof-run proof-run
           :interfaces (interfaces-of spec-ns laws opts))))

(defn- unqualify-detail
  "Each result's :detail with the target's and the spec's names written
  bare."
  [target spec-ns results]
  (let [unq (fn unq [f]
              (cond (and (symbol? f) (contains? #{(name target) (name spec-ns)} (namespace f)))
                    (symbol (name f))
                    (seq? f) (apply list (map unq f))
                    (vector? f) (mapv unq f)
                    :else f))]
    (mapv (fn [r] (if (:detail r)
                    (update r :detail (fn [d] (mapv (fn [[t v]] [(unq t) v]) d)))
                    r))
          results)))

(defn- with-more-trials
  "State st with the prover's results, a law it could not prove given
  more trials."
  [{:keys [proof-run timed e ctx opts spec-ns target proof-e anns seed writ-version] :as st}]
  ;; a law the prover could not prove rests on its tests alone, so it
  ;; gets more of them
  (let [results (timed :more-trials
                       #(let [wrapped (wrap! e)]
                          (try (cond-> (more-trials ctx (:results proof-run) opts spec-ns target (:ns proof-e) writ-version)
                                 ;; and where the order of tied items decides
                                 (seq (:writ.spec/tie-sorts opts))
                                 (tie-trials ctx anns target (:writ.spec/tie-sorts opts) (or seed 42)))
                               (finally (unwrap! wrapped)))))]
    (assoc st :results (mapv #(brun/inconclusive % nil) (unqualify-detail target spec-ns results)))))

(defn- with-kernel
  "State st with, when opts ask (:kernel) or the spec/laws ask for
  `:require :kernel` (and `:kernel false` is not set), each proved or tested
  law taken to writ's kernel (writ.lean.clj-model.laws, loaded only then):
  its :kernel entry, the report's summary and the evidence a bundle carries."
  [{:keys [opts results laws level spec-ns tenv timed e target writ-version] :as st}]
  (let [k (:kernel opts)
        run-kernel? (or (and (some? k) (not (false? k)))
                        (and (not (false? k)) (evidence/needs-kernel? level laws)))]
    (if run-kernel?
      (let [kopts (if (map? k) k {})
            ;; a model check's certificates, which the kernel builds over the laws' theorems,
            ;; a transition's block template read as the laws are
            qualify #(qualified-prop st {:prop %})
            certs (into (vec (model-check/kernel-certificates spec-ns e qualify))
                        ((requiring-resolve 'writ.spec.action-model/kernel-certificates) spec-ns e qualify))
            kopts (cond-> kopts
                    (seq certs) (assoc :writ.lean.clj-model.laws/certificates certs)
                    (evidence/needs-kernel? level laws) (assoc :writ.lean.clj-model.laws/attempt-evaluated true))
            ;; the outcome of an earlier check of the same laws, code and writ, once the
            ;; kernel has checked its evidence again (writ.spec.kernel-cache)
            {:keys [results evidence certificates cache]}
            (timed :kernel #((requiring-resolve 'writ.spec.kernel-cache/check-laws)
                             (when-not (= false (:cache opts)) (or (:cache-dir opts) ".writ-cache"))
                             {:spec-ns spec-ns :target target :writ-version writ-version :assumes (:assumes e)}
                             results tenv kopts
                             (fn [] ((requiring-resolve 'writ.lean.clj-model.laws/check-laws) spec-ns results tenv kopts))))]
        ;; what reads opts after this, the invariants' compositions and the shell's laws,
        ;; is taken to the kernel as this check's laws were
        (assoc st :opts (assoc opts :kernel (or k true))
               :results results :kernel-evidence evidence :kernel-certificates certificates
               :kernel-cache cache
               :kernel-summary ((requiring-resolve 'writ.lean.clj-model.laws/coverage) results)))
      st)))

(defn- with-invariants
  "State st with, for a behaviour spec's invariants, each failing obligation's counterexample
  to induction, each failing runs law's run, and a summary of each invariant
  (writ.spec.behaviour-induction), the kernel's check of its composition among them when
  opts ask for the kernel."
  [{:keys [e spec-ns results opts kernel-certificates] :as st}]
  (let [st (cond
             (and (model-check/declared? e) (seq (induction/invariants e)))
             (let [{:keys [summaries] :as mc} (model-check/results-with spec-ns e results
                                                                       (assoc opts ::model-check/kernel kernel-certificates))]
               (assoc st :invariant-results summaries :model-check (dissoc mc :summaries)))
             (seq (induction/invariants e))
             (let [{:keys [results summaries]} (induction/results-with spec-ns e results opts)]
               (assoc st :results results :invariant-results summaries))
             :else st)]
    ;; and each temporal property's verdict: its search, its ranking's proof (writ.spec.liveness-rank)
    (if (seq (liveness/properties e))
      (assoc st :temporal-results (liveness-rank/results-with spec-ns e (:results st) (:invariant-results st)
                                                              (cond-> opts kernel-certificates
                                                                (assoc ::model-check/kernel kernel-certificates))))
      st)))

(defn- with-required-evidence
  "State st with each law held to the evidence its level asks, once the
  kernel, when it ran, has given its own."
  [{:keys [results laws level] :as st}]
  (assoc st :results (require-evidence
                       results
                       ;; a lemma is there to be cited, so it must be proved
                       (mapv #(if (evidence/lemma? %) (assoc-in % [:opts :require] :proved) %) laws)
                       level)))

(defn- adequacy-props
  "The props of the results and the spec's machines a stand-in must
  pass, each with the law it is credited to."
  [{:keys [results e publics interns target spec-ns]}]
  (concat (keep #(when-let [p (:prop %)]
                   (cond-> (vary-meta p assoc :writ.spec/law
                                      ;; an exists never rejects a stand-in
                                      (when-not (or (:graph %) (evidence/guard-law? %)
                                                    (quant? (second (leading-foralls p)))
                                                    (head? p "exists"))
                                        (:law %))
                                      :writ.spec/example (some-> (:example %) (assoc :spec-ns spec-ns)))
                     (:hypothesis-witness %)
                     (vary-meta assoc :writ.spec/witness (:hypothesis-witness %))))
                (remove #(or (evidence/lemma? %) (:step-of %) (evidence/termination? %) (evidence/totality? %)) results))
          (for [m (:machines e)]
            (qualify (machine-prop m e) #{} publics interns
                     target spec-ns))))

(defn- stand-in-maker
  "The fn giving the extra stand-ins of signed fn nm, or nil: mutants of
  its source, on request, as they cost a static check each, and a sort's
  ties the other way round, where the laws saw ties: a tie-break they may
  not pin."
  [{:keys [opts e target ctx seed spec-ns]}]
  (let [mut? (= :mutants (:adequacy opts))
        sorts (:writ.spec/tie-sorts opts)
        named (named-wrong e spec-ns)]
    (when (or mut? (seq sorts) (seq named))
      (fn [nm sig]
        (concat (when mut? (mutants e target nm sig ctx (or seed 42) 12))
                (when (seq sorts) (tie-flips target nm sig ctx (or seed 42) sorts))
                (get named nm))))))

(defn- with-adequacy
  "State st with whether its laws are sound and, when they are, what
  the stand-ins of each signed fn came to."
  [{:keys [results opts timed ctx target publics anns trials seed e] :as st}]
  (let [sound? (not-any? #(contains? #{:failed :vacuous :inconclusive} (:status %)) results)
        ;; with the stand-ins off, the implementations the spec rejects
        ;; are still judged: the spec said they are wrong
        named-only? (= false (:adequacy opts))
        per-fn (if (and sound? (or (not named-only?) (seq (:rejects e))))
                 (timed :adequacy #(binding [*named-only* named-only?]
                                     (adequacy ctx target
                                             ;; an arity f%n of a public multi-arity f too;
                                             ;; a record's constructors are what its fields make them
                                             (sort (filter (fn [f] (and (contains? publics (or (first (arity/split-name f)) f))
                                                                        (not (contains? (record-ctors e) f))))
                                                           (if named-only? (distinct (map :fn (:rejects e))) (keys anns))))
                                             ;; a step's witness is found by search, so a stand-in
                                             ;; that misses it may only be unlucky: it pins nothing
                                             anns (adequacy-props st)
                                             {:trials trials :seed (or seed 42)}
                                             (stand-in-maker st))))
                 [])]
    (assoc st :sound? sound? :per-fn per-fn :named-only? named-only?)))

(defn- law-contradictions
  "The laws that contradict one another, when any failed."
  [{:keys [results target anns spec-ns ctx seed]}]
  (when (some #(= :failed (:status %)) results)
    (let [signed (set (map #(symbol (name target) (name %)) (keys anns)))]
      (contradictions
        (for [r results :when (and (:prop r) (not (evidence/lemma? r)))]
          {:name (:law r) :prop (:prop r)})
        results signed
        #(eval-in spec-ns %)
        #(type->gen % (:tenv ctx))
        (into {} (for [[f sig] anns]
                   [(symbol (name target) (name f)) (plain (:ret sig))]))
        (or seed 0)))))

(defn- with-law-summary
  "State st with its gaps, lemmas, proved laws and contradictions, and
  its results as the report gives them: lemmas out, :prop read."
  [{:keys [per-fn results spec-ns refs] :as st}]
  (let [gaps (vec (for [{f :fn s :survivors} per-fn :when (seq s)]
                    {:fn f :survivors s}))
        lemma-results (mapv #(-> % (dissoc :prop :lemma :law) (assoc :lemma (:law %)))
                            (filter evidence/lemma? results))
        proved-props (vec (for [r results
                                :when (and (:prop r) (= :proved (:status r)) (not (evidence/lemma? r)))]
                            {:name (symbol (str spec-ns) (str (:law r)))
                             :prop (erase-law (:prop r) refs spec-ns)
                             :assumptions-used (vec (:assumptions-used r))}))
        contras (law-contradictions st)]
    (assoc st :gaps gaps :lemma-results lemma-results :proved-props proved-props :contras contras
           ;; whether each law is about every input, read before :prop goes
           :results (mapv #(cond-> (dissoc % :prop) (head? (:prop %) "forall") (assoc :writ.spec/general true))
                          (remove evidence/lemma? results)))))

(defn- shut-guards
  "The guards a graph's runs walked never let pass, as text."
  [walked]
  (sort (for [[[st fe] {:keys [refused passed]}] (:refusals walked)
              :when (and (pos? refused) (zero? passed))]
          (str "the guard of " fe " from " (pr-str st)
               " refused all " refused " of its steps, half of them"
               " searching " (* 3 guard-draws) " draws for arguments it takes"))))

(defn- unreached-final-error
  "The failure of graph g's runs walked, seeded run-seed, to reach final
  state f."
  [g walked run-seed f]
  {:seed run-seed
   :reason (let [shut (shut-guards walked)]
             (str "no run of " (:runs (second g)) " reached "
                  (pr-str f) " in " (or (:depth (second g)) default-depth)
                  " steps; a run from the start should reach every final state"
                  (if (seq shut)
                    (str ": " (str/join "; " shut)
                         ". Check that the guard can hold from the states a run reaches")
                    ", so walk more runs, or longer ones (:depth)")))})

(defn- graph-reached
  "The states of graph g its edges reach from its start, or nil."
  [g]
  (let [[_ gm] g
        st (:start gm)
        start (if (vector? st) (first st) st)
        es (for [{:keys [from key tos]} (graph-edges g), t tos]
             [from key t])]
    (when start (reachable es start))))

(defn- graph-run-errors
  "What graph g's runs walked found wrong: the runs that failed, and each
  final state reached that no run visited."
  [g walked reached run-seed]
  (vec (concat
         (map #(assoc % :seed run-seed) (:failures walked))
         (when (and walked (empty? (:failures walked))
                    (seq (:visited walked)))
           (for [f (:final (second g))
                 :when (and (contains? reached f)
                            (not (contains? (:visited walked) f)))]
             (unreached-final-error g walked run-seed f))))))

(defn- graph-summary
  "Graph g's result, from its errors, rule errors and run errors."
  [{:keys [results e]} g errs rules run-errs]
  (let [obls (filter #(= (first g) (:graph %)) results)
        ok? (and (empty? errs) (empty? rules) (empty? run-errs))]
    (cond-> {:graph (first g) :states (count (:states (second g)))
             :edges (count (graph-edges g))
             :status (if ok? :ok :failed)
             :writ.spec/obligations (count obls)
             :writ.spec/steps (count (filter #(and (= (first g) (:step-of %)) (evidence/graph-step? %)
                                          (= :witnessed (:status %)))
                                    results))
             :writ.spec/unproved (count (remove evidence/writ-proved? obls))}
      (and ok? (:runs (second g))) (assoc :runs (:runs (second g)))
      (and ok? (some #(= (first g) (first %)) (:invariants e)))
      (assoc :writ.spec/held (vec (distinct (for [[g' st] (:invariants e)
                                         :when (= g' (first g))] st))))
      (seq errs) (assoc :errors errs)
      (seq rules) (assoc :rules rules)
      (seq run-errs) (assoc :runs-failed run-errs))))

(defn- graph-result
  "What graph g came to: its wiring, start, invariants and rules, and
  runs walked from its start."
  [{:keys [publics interns target spec-ns anns refs tenv e data-tenv seed] :as st} g]
  (let [q #(qualify % #{} publics interns target spec-ns)
        errs (vec (concat (graph-flow-errors g anns refs)
                          (graph-start-errors g spec-ns tenv q (:invariants e))
                          (invariant-errors g (:invariants e))
                          (vacuous-invariants g (:invariants e) refs data-tenv)))
        rules (graph-rule-errors g)
        run-seed (or seed (rand-int 1000000))
        walked (graph-runs g spec-ns tenv (:invariants e) q run-seed)
        reached (graph-reached g)
        run-errs (graph-run-errors g walked reached run-seed)]
    (graph-summary st g errs rules run-errs)))

(defn- shell-kernel-coverage
  "The kernel summary of shell-results (those taken to the kernel), or nil."
  [shell-results]
  (let [ks (keep :kernel shell-results)]
    (when (seq ks)
      {:checked (count (filter #(= :kernel-checked (:status %)) ks))
       :laws (count ks)
       :not-checked (into (sorted-map) (frequencies (keep :reason ks)))})))

(defn- fold-shell-kernel
  "State st with shell kernel evidence and shell kernel summary folded in."
  [st shell-results shell-ev]
  (let [shell-cov (shell-kernel-coverage shell-results)]
    (cond-> st
      (seq (:laws shell-ev))
      (update :kernel-evidence #(assoc (or % {}) :shell shell-ev))
      shell-cov
      (update :kernel-summary #(assoc (or % {:checked 0 :tested-checked 0 :laws 0 :not-checked {}})
                                      :shell shell-cov)))))

(defn- with-code-results
  "State st with what the target's calls, flows, machines and graphs
  came to."
  [{:keys [e target timed] :as st}]
  (let [target-forms (book/read-forms (source-url target))
        forms-of (memoize #(book/read-forms (source-url %)))
        call-results (check-calls e target-forms forms-of)
        flow-results (check-flows e target-forms forms-of)
        machine-results (mapv #(check-machine % e target) (:machines e))
        graph-results (timed :graphs #(mapv (fn [g] (graph-result st g)) (:graphs e)))
        {shell-results :results shell-ev :kernel-evidence} (check-shell-with-evidence st)]
    (-> (assoc st :call-results call-results :flow-results flow-results
               :machine-results machine-results :graph-results graph-results
               ;; a constructor a fn returns that no form of the spec names
               :unsaid (unsaid st)
               :effect-results (check-effects e)
               :shell-results shell-results
               :recorded-results (check-recorded e)
               :runner-results (check-runners e))
        (fold-shell-kernel shell-results shell-ev))))

(defn- silent-laws
  "A law of the spec's own that, on its own, tells no stand-in of any fn
  it calls from the real one."
  [per-fn named-only? e]
  ;; a family's law states the structure of an operation, not which
  ;; result it gives, so a constant meeting it is no news
  (let [with (if named-only? [] (filter #(pos? (or (:impostors %) 0)) per-fn))
        credited (set (mapcat :credited with))
        family (set (keep #(when (:family %) (:name %)) (:laws e)))]
    (vec (for [l (sort-by str (distinct (mapcat :about with)))
               :when (not (contains? credited l))
               :when (not (contains? family l))]
           {:law l :fns (vec (sort-by str (keep #(when (contains? (:about %) l) (:fn %))
                                                with)))}))))

(defn- check-ok?
  "Did everything in state st hold, problems aside?"
  [{:keys [sound? gaps base results lemma-results call-results flow-results
           machine-results graph-results e assumed unsaid effect-results shell-results recorded-results runner-results
           invariant-results]} problems]
  (and sound? (empty? gaps) (empty? (:unspecified base))
       (not-any? #(contains? #{:unproved :inconclusive} (:status %)) results)
       (every? #(= :proved (:status %)) lemma-results)
       (every? #(= :ok (:status %)) call-results)
       (every? #(= :ok (:status %)) flow-results)
       (every? #(= :ok (:status %)) machine-results)
       (every? #(= :ok (:status %)) graph-results)
       (empty? problems)
       (not-any? :blocking (:questions e))
       (every? #(= :held (:status %)) assumed)
       (empty? unsaid)
       (every? #(= :ok (:status %)) effect-results)
       (every? #(= :ok (:status %)) shell-results)
       (every? #(= :ok (:status %)) recorded-results)
       (every? #(= :ok (:status %)) runner-results)
       ;; a run the model checker found that breaks an invariant
       (not-any? #(= :violated (:verdict %)) invariant-results)))

(defn- check-report
  "The report of state st, before its record."
  [{:keys [base results gaps call-results flow-results imports interfaces proved-props lemma-results
           contras e assumed graph-results level machine-results per-fn publics anns named-only?
           kernel-summary kernel-cache unsaid effect-results shell-results recorded-results runner-results
           invariant-results temporal-results model-check] :as state}]
  (let [graphless (and (empty? (:graphs e)) (empty? (:machines e)))
        problems (vec (concat (:failed imports) (:failed interfaces)))]
    (cond-> (assoc base :laws results :gaps gaps :calls call-results :flows flow-results
                   :uses (:report imports)
                   :interfaces (vec (:report interfaces))
                   ;; the proved laws, erased and qualified, for a spec that uses this one
                   :writ.spec/proved-props proved-props
                   :lemmas lemma-results
                   :problems problems
                   :contradictions (mapv #(dissoc % :call) contras)
                   :writ.spec/contradictions contras
                   :questions (vec (:questions e))
                   :assumptions (mapv #(dissoc % :prop :counterexample :detail :original :trial :law) assumed)
                   :writ.spec/assumed assumed
                   :graphs (mapv #(dissoc % :writ.spec/unproved :writ.spec/obligations :writ.spec/steps :writ.spec/held :runs-failed) graph-results)
                   :proof (proof-coverage results level)
                   :machines (mapv #(dissoc % :shown :step) machine-results)
                   :rejected (mapv #(select-keys % [:fn :laws :rejected]) per-fn)
                   :silent (silent-laws per-fn named-only? e)
                   :unsaid (vec unsaid)
                   :effects effect-results
                   :shell shell-results
                   :recorded (vec recorded-results)
                   :runners runner-results
                   ;; with no graph or machine, no fn is off one
                   :off-graph (if graphless
                                []
                                (vec (sort-by str (remove (some-fn (step-fns e) (record-ctors e))
                                                          (filter #(contains? publics %) (keys anns))))))
                   :ok (check-ok? state problems))
      kernel-summary (assoc :kernel kernel-summary)
      kernel-cache (assoc :kernel-cache kernel-cache)
      (seq invariant-results) (assoc :invariants invariant-results)
      (seq temporal-results) (assoc :temporals temporal-results)
      model-check (assoc :model-check model-check))))

(defn- kernel-evidence-name
  "The name of the kernel evidence file of a check's bundle: the bundle's
  own name with .kernel.edn after it."
  [spec-ns opts]
  (str (if-let [b (:bundle opts)] (.getName (io/file b)) (str spec-ns ".bundle")) ".kernel.edn"))

(defn- kernel-required
  "The laws of results whose requirement rests on the kernel's evidence:
  any law under `:require :kernel`, or a fn's totality law writ only tested
  under `:require :total`."
  [results level]
  (vec (for [r results
             :when (evidence/kernel-required? r level)]
         (:law r))))

(defn- kernel-evidence-of
  "[reference text] of the kernel evidence of the laws and shell laws
  writ's kernel checked, the tested ones with the proved: the text of the
  evidence file, and the bundle's reference to it, with the laws of results
  whose required proof is the kernel's (:required). Context map supplies
  :level, :spec-ns, and :opts. nil when the kernel checked none."
  [kernel-evidence results {:keys [level spec-ns opts]}]
  (let [ks (vec (:laws kernel-evidence))
        shell (:shell kernel-evidence)
        sks (vec (:laws shell))
        required (kernel-required results level)]
    (when (or (seq ks) (seq sks))
      (let [text (hash/pr-full (cond-> {:writ.kernel/evidence 1 :spec spec-ns
                                        :laws ks}
                                 (seq ks) (assoc :export (:export kernel-evidence))
                                 (seq (:certificates kernel-evidence))
                                 (assoc :certificates (:certificates kernel-evidence))
                                 (seq sks)
                                 (assoc :shell {:laws sks :export (:export shell)})))]
        [(cond-> {:file (kernel-evidence-name spec-ns opts) :sha256 (hash/sha256 text)
                  :laws (mapv :law ks)}
           (seq sks) (assoc :shell-laws (mapv :law sks))
           (seq required) (assoc :required required))
         text]))))

(defn- with-record
  "Report r with the prover's reuse, the obligations, the record of the
  check and its proof evidence, and the text of its kernel evidence file."
  [r {:keys [proof-run e spec-ns laws level target kernel-evidence opts interfaces assumed trials max-size]}]
  (let [r (cond-> r (:reuse proof-run) (assoc :reuse (:reuse proof-run)))
        r (assoc r :obligations (obligation-status (obligations* e) r))
        r (assoc r :writ.spec/record (record-of e spec-ns laws r level))
        ev (some-> (:evidence proof-run)
                   (assoc :spec spec-ns :target target
                          ;; what verify loads, by its sha256
                          :sources (bundle/loaded-sources (source-roots e spec-ns laws))
                          ;; what the check said of each law it ran
                          :statuses (into (sorted-map)
                                          (concat (map (juxt :lemma :status) (:lemmas r))
                                                  (map (juxt :law :status) (:laws r))))
                          ;; the proof namespace the check read, false for none
                          :proof (or (:ns (:writ.spec/proof e)) false)
                          ;; the bundles of the nested specs whose interfaces laws rely on
                          :nested (vec (:evidence interfaces))
                          ;; how each assumption law that held was tried, to try it again
                          :assumption-trials
                          {:trials trials :max-size max-size
                           :seeds (into (sorted-map)
                                        (for [{a :assumption st :status s :seed} assumed
                                              :when (and a (= :held st))]
                                          [a s]))})
                   (cond-> (:depth opts) (assoc :depth (:depth opts))))
        [kref ktext] (when ev
                       (kernel-evidence-of kernel-evidence (:laws r)
                                           {:level level :spec-ns spec-ns :opts opts}))]
    (cond-> (assoc r :writ.spec/proof-evidence
                   (some-> ev (cond-> kref (assoc :kernel kref)) bundle/artifact))
      ktext (assoc :writ.spec/kernel-evidence ktext))))

(defn- held-to-baseline
  "Report r, failing when the spec is held to a baseline, other than the
  record this check writes, that is missing or that it is weaker than."
  [r {:keys [e opts spec-ns]}]
  (let [baseline (:baseline e)]
    (if (and baseline (not= baseline (:record opts)))
      (let [f (io/file baseline)]
        (if-not (.exists f)
          (assoc r :ok false
                 :baseline-problems [(str "the spec is held to the baseline " baseline
                                          ", which does not exist; write it from a check its owner"
                                          " agrees with: (writ.spec/check '" spec-ns " {:record \""
                                          baseline "\"})")])
          (let [weak (remove #(= :claimed-pass (:what %))
                             (:weakened (attest (edn/read-string (slurp f)) (:writ.spec/record r))))]
            (if (seq weak)
              (assoc r :ok false
                     :baseline-problems (into [(str "the spec is weaker than its baseline " baseline
                                                    "; its owner takes a new record to accept a change:")]
                                              (map #(str "  " (weakening-text %)) weak)))
              r))))
      r)))

(defn- finish-check!
  "Report r written where opts ask, with its message and timings."
  [r {:keys [opts machine-results graph-results timings]}]
  (when-let [path (:record opts)]
    (spit path (hash/pr-full (:writ.spec/record r))))
  (when-let [path (:bundle opts)]
    (spit-whole! (io/file path) (hash/pr-full (:writ.spec/proof-evidence r)))
    ;; the kernel evidence beside the bundle, as the bundle names it
    (when-let [kref (:kernel (:writ.spec/proof-evidence r))]
      (spit-whole! (bundle/kernel-evidence-file path kref) (:writ.spec/kernel-evidence r))))
  (assoc r :message (format-report (assoc r :machines machine-results
                                          :graphs graph-results
                                          :writ.spec/explain (:explain opts)))
         :timings (timings)))

(defn- with-synthesis
  "State st, when opts ask (:synthesize), with its behaviour spec as the searches for a
  strengthening of each invariant and a rank of each unranked property make it
  (writ.spec.synthesis, loaded only then): what they find, the laws then prove."
  [{:keys [opts e spec-ns timed] :as st}]
  (if (and (:synthesize opts) (:behaviour-graph e))
    (assoc st :e (timed :synthesis #((requiring-resolve 'writ.spec.synthesis/with-found) spec-ns e opts)))
    st))

(defn- check*
  [spec-ns opts]
  (check-opts! opts)
  (let [st (assoc (check-start spec-ns opts)
                  ;; which writ checks: read once, so what this check
                  ;; saves to the cache is keyed by the sources it ran
                  :writ-version (writ-version))]
    (if (or (not (:ok (:static st))) (seq (:ambiguous st)))
      (static-failure-report st)
      (let [st (-> st
                   with-synthesis
                   with-check-env
                   with-law-results
                   with-proof-run
                   with-more-trials
                   with-kernel
                   with-invariants
                   with-required-evidence
                   with-adequacy
                   with-law-summary
                   with-code-results)]
        (-> (check-report st)
            (with-record st)
            (held-to-baseline st)
            (finish-check! st))))))

(defn check!
  "`check`, throwing with the report's message when anything fails."
  ([spec-ns] (check! spec-ns {}))
  ([spec-ns opts]
   (let [r (check spec-ns opts)]
     (if (:ok r)
       r
       (throw (ex-info (:message r) {:writ/error true :report r}))))))
