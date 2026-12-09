(ns writ.test-runner
  "Hand-rolled test runner. Keeps the project dependency-free.

    jolt -M:test                     every test namespace, spread over jolt
                                     processes (WRIT_TEST_JOBS, default 4),
                                     the slow ones split into shards
    jolt -M:test --serial            every namespace in this process
    jolt -M:test --run NS[:i/n] ...  these namespaces in this process, a
                                     shard i of n taking every nth test

  Exits non-zero on any failure."
  (:require [clojure.java.shell :as sh]
            [clojure.string :as str]
            [clojure.test :as t]))

(def test-namespaces
  '[writ.check-test writ.lower-test writ.book-test writ.measure-test writ.termination-test writ.loop-test writ.gaps-test writ.spec-test writ.prove-test writ.evidence-test
    writ.graph-test writ.solve-test writ.symbolic-test writ.proof-test writ.flow-test writ.shell-test
    writ.bench-test writ.domain-test writ.record-test writ.assume-test writ.frame-test writ.entity-test writ.ensures-test writ.throws-test writ.elicit-test writ.actors-test writ.starved-test writ.speed-test writ.vet-test writ.compose-test writ.draws-test writ.contract-replay-test writ.bundle-test writ.assumption-profile-test writ.reuse-test writ.trusted-base-test writ.kernel.level-test writ.kernel.export-test writ.kernel.tc-test writ.kernel.inductive-test writ.kernel.acceptance-test writ.kernel.soundness-test writ.kernel.admission-test writ.kernel.reduce-test writ.kernel.typechecker-test writ.kernel.replay-test writ.kernel.expr-test writ.kernel.mvar-test writ.lean.meta-test writ.lean.meta-transparency-test writ.lean.discr-tree-test writ.lean.instance-test writ.lean.instance-lean-test writ.lean.instance-registry-test writ.lean.default-instance-test writ.lean.constructions-test writ.lean.injectivity-test writ.lean.indpred-below-test writ.lean.sizeof-test writ.lean.sizeof-nested-test writ.lean.meta.fvar-subst-test writ.lean.meta.kabstract-test writ.lean.meta.match.basic-test writ.lean.meta.match.matcher-info-test writ.lean.meta.match.matcher-app-test writ.lean.meta.match.match-test writ.lean.surface.pp-test writ.lean.surface.elaborate-test writ.lean.surface.match-test writ.lean.surface.binop-test writ.lean.surface.clj-surface-test writ.lean.surface.list-literal-test writ.lean.surface.binop-coercion-test writ.lean.surface.if-comparison-carrier-test writ.lean.surface.clj-refusals-test writ.lean.surface.inferred-forms-test writ.lean.surface.lean-namespace-test writ.lean.elab.structural-test writ.lean.structural-eqns-test writ.lean.structural-mutual-test writ.lean.mutual-structural-fns-test writ.lean.nested-inductive-test writ.lean.indexed-inductive-test writ.lean.inductive-elaboration-test writ.lean.core-test writ.lean.elab-expected-type-test writ.lean.tactic.basic-tactics-test writ.lean.tactic.apply-goals-test writ.lean.tactic.cases-test writ.lean.tactic.subst-direction-test writ.lean.tactic.tactic-errors-test writ.lean.tactic.unify-test writ.lean.tactic.small-forms-test writ.lean.tactic.sorry-test writ.lean.tactic.tactic-test writ.lean.tactic.smoke-test writ.lean.tactic.level1-test writ.lean.tactic.splitter-no-confusion-test writ.lean.matcher-eqns-test writ.lean.tactic.decide-test writ.lean.tactic.omega-constants-test writ.lean.tactic.omega-lean-corpus-test writ.lean.tactic.omega-stage1-test writ.lean.tactic.omega-int-scalar-test writ.lean.tactic.omega-cast-split-test writ.lean.tactic.omega-quorum-test writ.lean.omega-conformance-test writ.lean.bool-decide-conformance-test writ.lean.tactic.simp-test writ.lean.tactic.simp-arg-modifiers-test writ.lean.tactic.simp-arg-placeholder-test writ.lean.tactic.simp-edge-test writ.lean.tactic.simp-inverse-test writ.lean.tactic.simp-let-test writ.lean.tactic.simp-location-test writ.lean.tactic.simp-matcher-test writ.lean.tactic.simp-pre-test writ.lean.tactic.simp-projection-test writ.lean.tactic.simp-selection-test writ.lean.tactic.simp-unknown-test writ.lean.tactic.advanced-test writ.lean.tactic.branching-test writ.lean.tactic.language-test writ.lean.tactic.error-test writ.lean.tactic.nat-equations-test writ.lean.tactic.rcases-test writ.lean.tactic.smart-unfolding-test writ.lean.tactic.unfold-test writ.lean.tactic.tactic-constants-test writ.lean.tactic.local-context-test writ.lean.tactic.carriers-test writ.lean.tactic.rw-reducible-test writ.lean.tactic.bool-reasoning-test writ.lean.list-conformance-test writ.lean.nat-int-conformance-test writ.lean.option-prod-conformance-test writ.lean.records-conformance-test writ.lean.clj-core-conformance-test writ.lean.clj-model-test writ.lean.clj-model-colls-test writ.lean.clj-model-rec-test writ.lean.clj-model-proof-test writ.lean.clj-model-sources-test writ.lean.clj-model-contract-test writ.lean.clj-model-e2e-test writ.lean.clj-model-lists-test writ.lean.clj-model-laws-test])

(def ^:private shards
  "How many processes a slow namespace is split over."
  '{writ.starved-test 4, writ.prove-test 3, writ.proof-test 2, writ.spec-test 2, writ.graph-test 2})

(defn- parse-task
  "\"ns\" or \"ns:i/n\" as [ns i n]."
  [s]
  (if-let [[_ nm i n] (re-matches #"(.+):(\d+)/(\d+)" s)]
    [(symbol nm) (parse-long i) (parse-long n)]
    [(symbol s) 0 1]))

(defn- run-task
  "Run shard i of n of namespace nm here; the report's counters."
  [[nm i n]]
  (require nm)
  (let [vs (->> (vals (ns-interns nm))
                (filter #(:test (meta %)))
                (sort-by str)
                (keep-indexed (fn [k v] (when (= i (mod k n)) v))))]
    (binding [t/*report-counters* (ref t/*initial-report-counters*)]
      (t/do-report {:type :begin-test-ns :ns (the-ns nm)})
      (t/test-vars vs)
      @t/*report-counters*)))

(defn- run-here [tasks]
  (let [cs (mapv run-task tasks)
        total (apply merge-with + {:test 0 :pass 0 :fail 0 :error 0} cs)]
    (println (str "WRIT-RESULT " (pr-str total)))
    total))

(defn- run-spread
  "Each task in a jolt process of its own, jobs at a time, the slow ones
  first; a task's output is printed whole when it fails."
  [jobs]
  (let [tasks (vec (for [nm (sort-by #(- (get shards % 1)) test-namespaces)
                         :let [n (get shards nm 1)]
                         i (range n)]
                     (if (= 1 n) (str nm) (str nm ":" i "/" n))))
        next-i (atom -1)
        lock (Object.)
        results (atom [])
        work (fn []
               (loop []
                 (let [k (swap! next-i inc)]
                   (when (< k (count tasks))
                     (let [task (nth tasks k)
                           t0 (System/currentTimeMillis)
                           {:keys [out err exit]} (sh/sh (or (System/getenv "JOLT") "jolt") "-M:test" "--run" task)
                           line (last (filter #(str/starts-with? % "WRIT-RESULT ") (str/split-lines (str out))))
                           c (when line (read-string (subs line (count "WRIT-RESULT "))))
                           ok? (and c (zero? exit) (zero? (+ (:fail c) (:error c))))]
                       (locking lock
                         (println (format "%-28s %4ds  %s" task (quot (- (System/currentTimeMillis) t0) 1000)
                                          (if c (str (:test c) " tests, " (:fail c) " failures, " (:error c) " errors")
                                              (str "exit " exit))))
                         (when-not ok? (println out) (println err)))
                       (swap! results conj (or c {:test 0 :pass 0 :fail 0 :error 1}))
                       (recur))))))]
    (run! deref (doall (repeatedly jobs #(future (work)))))
    (let [total (apply merge-with + {:test 0 :pass 0 :fail 0 :error 0} @results)]
      (println (str "\nRan " (:test total) " tests. " (:pass total) " assertions passed, "
                    (:fail total) " failures, " (:error total) " errors."))
      total)))

(defn -main [& args]
  (let [{:keys [fail error]}
        (case (first args)
          "--serial" (run-here (map #(vector % 0 1) test-namespaces))
          "--run" (run-here (map parse-task (rest args)))
          (run-spread (or (some-> (System/getenv "WRIT_TEST_JOBS") parse-long) 4)))]
    (shutdown-agents)
    (System/exit (if (zero? (+ (or fail 0) (or error 0))) 0 1))))
