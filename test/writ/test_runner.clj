(ns writ.test-runner
  "Hand-rolled test runner. Keeps the project dependency-free.

    jolt -M:test                     every test namespace, spread over jolt
                                     processes (WRIT_TEST_JOBS, default 4),
                                     the slow ones split into shards
    jolt -M:test --serial            every namespace in this process
    jolt -M:test --run NS[:i/n] ...  these namespaces in this process, a
                                     shard i of n taking every nth test

  WRIT_TEST_PART=i/n runs part i of n of the spread tasks, so CI can split the
  suite over n jobs; parts are balanced by each task's expected time.

  Exits non-zero on any failure."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as sh]
            [clojure.string :as str]
            [clojure.test :as t]))

(def test-namespaces
  "Every namespace in a test/**/*_test.clj file, so a new test file runs without being listed."
  (->> (file-seq (io/file "test"))
       (map str)
       (filter #(str/ends-with? % "_test.clj"))
       sort
       (keep #(second (re-find #"\(ns\s+([^\s)]+)" (slurp %))))
       (mapv symbol)))

(def ^:private shards
  "How many processes a slow namespace is split over."
  '{writ.starved-test 4, writ.prove-test 3, writ.proof-test 2, writ.spec-test 2, writ.graph-test 2
    writ.lean.clj-model-laws-test 4, writ.lean.clj-model-rec-test 2
    writ.behaviour-env-test 2, writ.behaviour-invariant-test 2, writ.ewd840-every-n-test 4})

(def ^:private seconds
  "Each task's time on a CI runner, four tasks at a time, in seconds on the slowest CPU GitHub
  gives one (an AMD EPYC 7763; the others take 0.45 to 0.75 of it), keyed by the task as
  --run takes it: \"ns\", or \"ns:i/n\" for each shard of a namespace in `shards`. Every task
  that runs on its own has one (writ.test-runner-test checks); the quick Lean namespaces that
  share a process are costed by `task-seconds`. Measured from CI's resource report (each
  task's wall time over its runner's CPU factor). Only used to balance WRIT_TEST_PART's
  parts; the runner prints measured against estimated time so stale ones show."
  {"writ.behaviour-invariant-test:1/2" 1700, "writ.lean.clj-model-rules-test" 200,
    "writ.lean.clj-model-desugar-test" 120, "writ.lean.clj-model-drive-test" 300, "writ.lean.clj-model-edges-test" 200, "writ.ewd840-every-n-test:1/4" 1400, "writ.invariant-kernel-test" 1590,
    "writ.open-records-test" 1550, "writ.liveness-test" 1430, "writ.synthesis-test" 1390,
    "writ.behaviour-env-test:1/2" 1330, "writ.lean.clj-model-laws-test:0/4" 960,
    "writ.lean.clj-model-rec-test:0/2" 360, "writ.action-vars-test" 1230,
    "writ.lean.clj-model-laws-test:3/4" 1150, "writ.event-vars-test" 1150,
    "writ.lean.clj-model-seq-conj-test" 1080, "writ.quint-temporal-test" 1050,
    "writ.vacuous-obligation-test" 1030,
    "writ.quint-sweep-test" 1030, "writ.lean.clj-model-laws-test:2/4" 1350,
    "writ.quint-conformance-test" 1220, "writ.model-check-test" 1020,
    "writ.behaviour-invariant-test:0/2" 950, "writ.lean.clj-model-laws-test:1/4" 930,
    "writ.lean.clj-model-literal-maps-test" 780, "writ.quint-games-test" 940,
    "writ.lean.clj-model-lemmas-test" 300, "writ.lean.clj-model-hints-test" 250,
    "writ.behaviour-env-test:0/2" 720, "writ.bundle-laws-test" 760, "writ.action-props-test" 960,
    "writ.order-test" 820, "writ.quint-lock-kernel-test" 860, "writ.action-live-test" 630,
    "writ.ewd840-every-n-test:2/4" 1250, "writ.ewd840-every-n-test:3/4" 1150, "writ.lean.clj-model-values-test" 620,
    "writ.families-test" 600, "writ.lean.clj-model-init-forms-test" 590,
    "writ.lean.clj-model-records-test" 560, "writ.quint-action-props-test" 520,
    "writ.behaviour-routing-test" 520, "writ.lean.clj-model-maps-test" 510, "writ.quint-lightclient-test" 320,
    "writ.quint-tendermint-test" 440, "writ.quint-tendermint-induction-test" 120, "writ.string-records-test" 300, "writ.quint-tendermint-validity-kernel-test" 2250, "writ.lean.clj-model-string-records-test" 460, "writ.quint-tendermint-msgset-test" 1900, "writ.quint-votes-test" 1030,
    "writ.event-basis-test" 500, "writ.private-vars-test" 480, "writ.lean.clj-model-lists-test" 420,
    "writ.lean.clj-model-arities-test" 460, "writ.prove-closed-records-test" 460,
    "writ.behaviour-concurrency-test" 430, "writ.lean.clj-model-proof-test" 420,
    "writ.agent-vars-test" 420, "writ.kernel.soundness-test" 470,
    "writ.kernel.action-certificate-evidence-test" 860, "writ.kernel.certificate-evidence-test" 590,
    "writ.behaviour-temporal-test" 420, "writ.lean.action-live-test" 390,
    "writ.behaviour-loops-test" 390, "writ.lean.clj-model-seq-strings-test" 420,
    "writ.behaviour-interface-test" 420, "writ.lean.ensure-session-test" 370, "writ.lean.check-memory-test" 360,
    "writ.lean.clj-model-contract-test" 350, "writ.lean.clj-model-total-test" 1250, "writ.lean.clj-model-state-test" 350,
    "writ.lean.clj-model-test" 350, "writ.lean.clj-model-217-test" 1060, "writ.lean.action-test" 330,
    "writ.lean.clj-model-finite-test" 380, "writ.quint-ics20-test" 330,
    "writ.ewd840-every-n-test:0/4" 1400, "writ.lean.clj-model-split-test" 360,
    "writ.lean.clj-model-sources-test" 370, "writ.ground-check-test" 250,
    "writ.quint-contracts-test" 240, "writ.run-test" 210, "writ.termination-test" 210,
    "writ.behaviour-data-chain-test" 220, "writ.behaviour-orders-test" 240, "writ.spec-test:0/2" 170, "writ.quint-ics23-test" 140,
    "writ.spec-test:1/2" 160, "writ.lean.clj-model-comprehension-test" 210,
    "writ.quint-cosmos-test" 180, "writ.lean.clj-model-throws-test" 150, "writ.loop-test" 140,
    "writ.compose-test" 140, "writ.starved-test:3/4" 120, "writ.recorded-replay-test" 120,
    "writ.vars-guards-walks-test" 120, "writ.symbolic-test" 120, "writ.proof-test:0/2" 120,
    "writ.prove-test:2/3" 120, "writ.lean.clj-core-conformance-test" 110, "writ.proof-test:1/2" 100,
    "writ.lean.clj-model-colls-test" 100, "writ.bundle-test" 90, "writ.bundle-trust-test" 90,
    "writ.bench-test" 90, "writ.bundle-generated-test" 80, "writ.lean.clj-model-rec-test:1/2" 390,
    "writ.graph-test:0/2" 80, "writ.starved-test:0/4" 70, "writ.prove-test:1/3" 70,
    "writ.behaviour-step-laws-test" 60, "writ.step-callers-test" 60, "writ.starved-test:2/4" 60,
    "writ.trusted-base-test" 90, "writ.starved-test:1/4" 60, "writ.speed-test" 50,
    "writ.draws-test" 50, "writ.prove-kind-test" 50, "writ.graph-test:1/2" 40,
    "writ.evidence-test" 40, "writ.evidence-model-test" 40, "writ.flow-test" 40, "writ.quint-fixtures-test" 40,
    "writ.assume-test" 40, "writ.behaviour-vars-test" 30, "writ.total-test" 30,
    "writ.arities-test" 30, "writ.step-map-test" 30, "writ.domain-test" 30, "writ.rejects-test" 30,
    "writ.witness-draws-test" 30, "writ.ensures-test" 30, "writ.prove-test:0/3" 30,
    "writ.throws-test" 30, "writ.entity-test" 20, "writ.unbounded-draws-test" 20,
    "writ.measure-test" 60, "writ.readable-paths-test" 20, "writ.reuse-test" 20,
    "writ.assumption-profile-test" 20, "writ.record-test" 20, "writ.mutual-test" 20,
    "writ.behaviour-test" 20, "writ.behaviour-chain-test" 20, "writ.frame-test" 20,
    "writ.records-test" 20, "writ.contract-replay-test" 20, "writ.values-test" 10,
    "writ.actors-test" 10, "writ.shell-test" 10, "writ.effects-test" 10,
    "writ.behaviour-outcomes-test" 10, "writ.solve-test" 10, "writ.multimethods-test" 10,
    "writ.lean-test" 10, "writ.retired-forms-test" 10, "writ.outcomes-test" 10,
    "writ.quint-effects-conformance-test" 10, "writ.steps-test" 10, "writ.exact-state-keys-test" 10,
    "writ.recorded-test" 10, "writ.recorded-values-test" 10, "writ.behaviour-plan-test" 10,
    "writ.prove-nan-test" 10, "writ.model-search-test" 10, "writ.model-search-store-test" 40, "writ.arms-test" 10,
    "writ.fakes-test" 10, "writ.fakes-store-test" 520, "writ.literal-test" 10, "writ.brand-test" 10, "writ.fit-counts-test" 10,
    "writ.type-graph-steps-test" 10, "writ.instrument-wrap-test" 10, "writ.split-test" 10,
    "writ.spec-of-test" 10, "writ.vet-test" 10, "writ.elicit-test" 10, "writ.gaps-test" 10,
    "writ.symbolic-finite-test" 10, "writ.prove-action-laws-test" 10, "writ.suite-test" 10,
    "writ.prove-ranges-test" 10, "writ.prove-sort-distinct-test" 20, "writ.prove-false-laws-test" 20, "writ.prove-returns-test" 20, "writ.prove-ends-test" 20, "writ.prove-ends-fuzz-test" 30, "writ.prove-returns-cache-test" 20, "writ.prove-returns-fuzz-test" 40, "writ.prove-lazy-test" 20, "writ.law-budget-test" 10, "writ.prove-finite-sets-test" 10,
    "writ.book-test" 10, "writ.source-test" 10, "writ.type-rep-test" 10, "writ.check-test" 10, "writ.nondet-test" 10, "writ.trace-test" 10,
    "writ.state-search-test" 10, "writ.pattern-test" 10, "writ.migrate-behaviour-test" 10,
    "writ.quint-itf-conformance-test" 10, "writ.lower-test" 10, "writ.test-runner-test" 10, "writ.writ-version-test" 20,
    "writ.lean.kernel-cache-test" 400})

(def ^:private lean-ns?
  "A namespace that admits Lean's Init (writ.kernel.init-env), half a minute or more of work a
  process does once, so these share processes unless they are slow enough to run on their own."
  #(re-find #"^writ\.(lean|kernel)\." (str %)))

(def ^:private together
  "Namespaces run in one process: the quick ones that admit Init, in four groups, so no one
  group runs long enough to hold up its part."
  (let [quick (filterv #(and (lean-ns? %) (not (contains? seconds (str %))) (not (shards %))) test-namespaces)
        size (quot (+ (count quick) 3) 4)]
    (filterv seq (mapv vec (partition-all (max 1 size) quick)))))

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

(defn- task-seconds
  "A task's expected seconds on CI: a group pays for Init once, then about 18 seconds a
  namespace (CI measured 380 to 950 for groups of 29)."
  [[t & more]]
  (if (seq more)
    (+ 90 (* 18 (inc (count more))))
    (get seconds t 60)))

(defn- drift
  "How far measured times, [[task seconds] ...], sit from their estimates: :ratio, the median
  of measured over estimated for tasks estimated at two minutes or more (this runner's speed
  against an EPYC 7763), and :stale, [task measured estimated] for each task more than its
  scaled estimate (and two minutes) away from it, worst first."
  [measured estimate]
  (let [rs (sort (for [[t m] measured :let [e (estimate t)] :when (>= e 120)] (/ m (double e))))
        ratio (if (seq rs) (nth rs (quot (count rs) 2)) 1.0)]
    {:ratio ratio
     :stale (->> (for [[t m] measured
                       :let [e (estimate t) off (abs (- m (* ratio e)))]
                       :when (> off (max 120 (* ratio e)))]
                   [t m e])
                 (sort-by (fn [[_ m e]] (- (abs (- m (* ratio e))))))
                 vec)}))

(defn- part-of
  "Part i of n of tasks (spec \"i/n\"), longest first onto the least loaded part, so the
  parts take about as long; every task when spec is nil. Longest first either way."
  [tasks spec]
  (if-let [[_ i n] (and spec (re-matches #"(\d+)/(\d+)" spec))]
    (let [i (parse-long i) n (parse-long n)
          parts (reduce (fn [parts t]
                          (let [k (apply min-key #(:load (nth parts %)) (range n))]
                            (-> parts (update-in [k :load] + (task-seconds t)) (update-in [k :tasks] conj t))))
                        (vec (repeat n {:load 0 :tasks []}))
                        (sort-by (comp - task-seconds) tasks))]
      (:tasks (nth parts i)))
    (vec (sort-by (comp - task-seconds) tasks))))

(defn- child-env
  "The environment of a spread test process: env with JOLT_STACK_LIMIT at 1g and JOLT_MAX_HEAP
  at 4g unless env sets them. Jolt's default stack limit is 80% of the heap ceiling, and a
  runaway recursion takes minutes and most of the machine's memory to reach it (writ-83t).
  Its default heap ceiling is a quarter of the machine's memory, 4g on CI's runners but 16g
  on a 64 GB machine, where the collector let a check's RSS reach two to three times what it
  kept live (writ-c7d.147); 4g is what CI runs every test under."
  [env]
  (merge {"JOLT_STACK_LIMIT" "1g" "JOLT_MAX_HEAP" "4g"} env))

(defn- spread-tasks
  "Every task run-spread runs, each a vector of --run arguments: the groups in `together`,
  then each other namespace, or each of its shards."
  []
  (let [grouped (set (apply concat together))]
    (into (mapv #(mapv str %) together)
          (for [nm (sort-by #(- (get shards % 1)) (remove grouped test-namespaces))
                :let [n (get shards nm 1)]
                i (range n)]
            [(if (= 1 n) (str nm) (str nm ":" i "/" n))]))))

(defn- print-drift
  "Measured against estimated time for this run's tasks, so a stale `seconds` shows in CI's log."
  [measured]
  (let [{:keys [ratio stale]} (drift measured task-seconds)
        name #(let [s (str/join " " %)] (if (< 60 (count s)) (str (subs s 0 57) "...") s))]
    (println (format "\nTask time: %ds measured, %ds estimated for an EPYC 7763; this runner at %.2f of it."
                     (long (reduce + (map second measured))) (long (reduce + (map (comp task-seconds first) measured)))
                     ratio))
    (if (seq stale)
      (do (println "Off their estimate (update `seconds` in test/writ/test_runner.clj):")
          (doseq [[t m e] stale]
            (println (format "  %-60s %5ds measured, %5ds expected (%ds on an EPYC 7763)"
                             (name t) (long m) (long (* ratio e)) (long (/ m ratio))))))
      (println "Every task within its estimate."))))

(defn- run-spread
  "Each task in a jolt process of its own, jobs at a time, the slow ones
  first; a task's output is printed whole when it fails."
  [jobs]
  (let [tasks (part-of (spread-tasks) (System/getenv "WRIT_TEST_PART"))
        times (atom [])
        next-i (atom -1)
        lock (Object.)
        results (atom [])
        work (fn []
               (loop []
                 (let [k (swap! next-i inc)]
                   (when (< k (count tasks))
                     (let [task (nth tasks k)
                           t0 (System/currentTimeMillis)
                           {:keys [out err exit]} (apply sh/sh (or (System/getenv "JOLT") "jolt") "-M:test" "--run"
                                                         (concat task [:env (child-env (into {} (System/getenv)))]))
                           line (last (filter #(str/starts-with? % "WRIT-RESULT ") (str/split-lines (str out))))
                           c (when line (read-string (subs line (count "WRIT-RESULT "))))
                           ok? (and c (zero? exit) (zero? (+ (:fail c) (:error c))))]
                       (swap! times conj [task (quot (- (System/currentTimeMillis) t0) 1000)])
                       (locking lock
                         (println (format "%-28s %4ds  %s" (str/join " " task) (quot (- (System/currentTimeMillis) t0) 1000)
                                          (if c (str (:test c) " tests, " (:fail c) " failures, " (:error c) " errors")
                                              (str "exit " exit))))
                         (when-not ok? (println out) (println err)))
                       (swap! results conj (or c {:test 0 :pass 0 :fail 0 :error 1}))
                       (recur))))))]
    (run! deref (doall (repeatedly jobs #(future (work)))))
    (let [total (apply merge-with + {:test 0 :pass 0 :fail 0 :error 0} @results)]
      (println (str "\nRan " (:test total) " tests. " (:pass total) " assertions passed, "
                    (:fail total) " failures, " (:error total) " errors."))
      (print-drift @times)
      total)))

(defn -main [& args]
  (let [{:keys [fail error]}
        (case (first args)
          "--serial" (run-here (map #(vector % 0 1) test-namespaces))
          "--run" (run-here (map parse-task (rest args)))
          (run-spread (or (some-> (System/getenv "WRIT_TEST_JOBS") parse-long) 4)))]
    (shutdown-agents)
    (System/exit (if (zero? (+ (or fail 0) (or error 0))) 0 1))))
