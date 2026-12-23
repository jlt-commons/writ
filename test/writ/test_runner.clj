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
    writ.behaviour-env-test 2, writ.behaviour-invariant-test 2, writ.ewd840-every-n-test 3})

(def ^:private seconds
  "A namespace's time on a CI runner, four tasks at a time, in seconds on the slowest CPU
  GitHub gives one (an AMD EPYC 7763; the others take 0.5 to 0.8 of it), for the slow ones;
  the rest take about a minute.
  Only used to balance WRIT_TEST_PART's parts."
  '{writ.lean.clj-model-laws-test 4420, writ.behaviour-invariant-test 2550,
    writ.behaviour-env-test 1940, writ.ewd840-every-n-test 1940, writ.open-records-test 1460,
    writ.synthesis-test 1400, writ.invariant-kernel-test 1370, writ.liveness-test 1270,
    writ.lean.clj-model-rec-test 1180, writ.event-vars-test 1040, writ.action-vars-test 1000,
    writ.lean.clj-model-seq-conj-test 990, writ.quint-temporal-test 910,
    writ.vacuous-obligation-test 810, writ.quint-sweep-test 780, writ.quint-conformance-test 750,
    writ.model-check-test 730, writ.order-test 660, writ.lean.clj-model-literal-maps-test 620,
    writ.action-props-test 610, writ.lean.clj-model-values-test 590,
    writ.lean.clj-model-records-test 580, writ.families-test 560, writ.bundle-laws-test 560,
    writ.action-live-test 550, writ.quint-action-props-test 540, writ.quint-lock-kernel-test 530,
    writ.behaviour-routing-test 520, writ.private-vars-test 500, writ.lean.clj-model-lists-test 470,
    writ.prove-closed-records-test 450, writ.lean.clj-model-maps-test 450,
    writ.behaviour-concurrency-test 430, writ.lean.clj-model-arities-test 410,
    writ.event-basis-test 410, writ.behaviour-temporal-test 410, writ.lean.action-live-test 390,
    writ.lean.clj-model-proof-test 390, writ.kernel.soundness-test 380, writ.agent-vars-test 370,
    writ.behaviour-loops-test 350, writ.lean.clj-model-contract-test 350,
    writ.lean.ensure-session-test 340, writ.lean.clj-model-sources-test 330,
    writ.behaviour-interface-test 330, writ.lean.clj-model-seq-strings-test 330,
    writ.lean.clj-model-split-test 320, writ.lean.clj-model-state-test 320,
    writ.lean.clj-model-test 320, writ.lean.action-test 320, writ.lean.clj-model-finite-test 300,
    writ.spec-test 290, writ.starved-test 290, writ.ground-check-test 240,
    writ.quint-games-test 660, writ.quint-contracts-test 150, writ.quint-cosmos-test 50, writ.quint-ics20-test 120, writ.quint-ics23-test 90, writ.quint-lightclient-test 160, writ.run-test 200, writ.termination-test 200, writ.proof-test 180,
    writ.prove-test 150, writ.behaviour-data-chain-test 150, writ.compose-test 140, writ.lean.clj-model-init-forms-test 650,
    writ.lean.clj-model-comprehension-test 250,
    writ.lean.clj-model-throws-test 140, writ.loop-test 130, writ.vars-guards-walks-test 130,
    writ.symbolic-test 130, writ.graph-test 110, writ.recorded-replay-test 110,
    writ.lean.clj-core-conformance-test 100, writ.lean.clj-model-colls-test 100,
    writ.kernel.share-test 60, writ.lean.collect-axioms-test 60})

(def ^:private shard-seconds
  "A shard's time, as `seconds` gives a namespace's, where a namespace's shards are uneven."
  {"writ.behaviour-invariant-test:1/2" 1690, "writ.ewd840-every-n-test:1/3" 1460,
    "writ.behaviour-env-test:0/2" 1340, "writ.lean.clj-model-laws-test:0/4" 1180,
    "writ.lean.clj-model-laws-test:1/4" 1130, "writ.lean.clj-model-rec-test:0/2" 1090,
    "writ.lean.clj-model-laws-test:3/4" 1090, "writ.lean.clj-model-laws-test:2/4" 1020,
    "writ.behaviour-invariant-test:0/2" 860, "writ.behaviour-env-test:1/2" 600,
    "writ.ewd840-every-n-test:0/3" 420, "writ.spec-test:0/2" 160, "writ.spec-test:1/2" 130,
    "writ.starved-test:3/4" 100, "writ.proof-test:0/2" 90, "writ.lean.clj-model-rec-test:1/2" 90,
    "writ.proof-test:1/2" 90, "writ.starved-test:0/4" 80, "writ.prove-test:2/3" 70,
    "writ.graph-test:0/2" 70, "writ.ewd840-every-n-test:2/3" 60, "writ.starved-test:2/4" 60,
    "writ.prove-test:1/3" 60, "writ.starved-test:1/4" 50, "writ.graph-test:1/2" 40,
    "writ.prove-test:0/3" 20})

(def ^:private lean-ns?
  "A namespace that admits Lean's Init (writ.kernel.init-env), half a minute or more of work a
  process does once, so these share processes unless they are slow enough to run on their own."
  #(re-find #"^writ\.(lean|kernel)\." (str %)))

(def ^:private together
  "Namespaces run in one process: the quick ones that admit Init, in four groups, so no one
  group runs long enough to hold up its part."
  (let [quick (filterv #(and (lean-ns? %) (not (seconds %)) (not (shards %))) test-namespaces)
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
  "A task's expected seconds on CI: a group pays for Init once, then a few seconds a namespace."
  [[t & more]]
  (if (seq more)
    (+ 90 (* 5 (inc (count more))))
    (or (get shard-seconds t)
        (let [[nm _ n] (parse-task t)] (quot (get seconds nm 60) n)))))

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

(defn- run-spread
  "Each task in a jolt process of its own, jobs at a time, the slow ones
  first; a task's output is printed whole when it fails."
  [jobs]
  (let [grouped (set (apply concat together))
        tasks (into (mapv #(mapv str %) together)
                    (for [nm (sort-by #(- (get shards % 1)) (remove grouped test-namespaces))
                          :let [n (get shards nm 1)]
                          i (range n)]
                      [(if (= 1 n) (str nm) (str nm ":" i "/" n))]))
        tasks (part-of tasks (System/getenv "WRIT_TEST_PART"))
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
      total)))

(defn -main [& args]
  (let [{:keys [fail error]}
        (case (first args)
          "--serial" (run-here (map #(vector % 0 1) test-namespaces))
          "--run" (run-here (map parse-task (rest args)))
          (run-spread (or (some-> (System/getenv "WRIT_TEST_JOBS") parse-long) 4)))]
    (shutdown-agents)
    (System/exit (if (zero? (+ (or fail 0) (or error 0))) 0 1))))
