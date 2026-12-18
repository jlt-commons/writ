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
  "A task's time on a CI runner (from a CI run, four tasks at a time, each part's times scaled
  by how fast its runner was), roughly, for the slow ones; the rest take about a minute.
  Only used to balance WRIT_TEST_PART's parts."
  '{writ.lean.clj-model-laws-test 3300, writ.behaviour-invariant-test 1890,
    writ.behaviour-env-test 1510, writ.ewd840-every-n-test 1320, writ.open-records-test 1090,
    writ.invariant-kernel-test 1050, writ.lean.clj-model-rec-test 930, writ.liveness-test 910,
    writ.synthesis-test 870, writ.lean.clj-model-seq-conj-test 820, writ.event-vars-test 800,
    writ.action-vars-test 720, writ.quint-temporal-test 590, writ.quint-sweep-test 580,
    writ.vacuous-obligation-test 580, writ.lean.clj-model-values-test 570,
    writ.action-props-test 530, writ.quint-conformance-test 520, writ.model-check-test 510,
    writ.lean.clj-model-literal-maps-test 440, writ.action-live-test 420, writ.order-test 420,
    writ.quint-lock-kernel-test 420, writ.lean.clj-model-records-test 420,
    writ.bundle-laws-test 410, writ.behaviour-routing-test 410, writ.families-test 380,
    writ.quint-action-props-test 350, writ.lean.clj-model-arities-test 350,
    writ.agent-vars-test 350, writ.lean.clj-model-maps-test 350, writ.prove-closed-records-test 320,
    writ.private-vars-test 320, writ.lean.clj-model-lists-test 320, writ.event-basis-test 310,
    writ.behaviour-concurrency-test 300, writ.lean.ensure-session-test 290,
    writ.lean.clj-model-proof-test 280, writ.behaviour-loops-test 280,
    writ.kernel.soundness-test 280, writ.lean.action-live-test 280,
    writ.lean.clj-model-finite-test 270, writ.lean.action-test 270,
    writ.behaviour-temporal-test 270, writ.behaviour-interface-test 270,
    writ.lean.clj-model-split-test 260, writ.lean.clj-model-contract-test 250,
    writ.lean.clj-model-sources-test 240, writ.lean.clj-model-seq-strings-test 230,
    writ.lean.clj-model-test 220, writ.lean.clj-model-state-test 210, writ.spec-test 210,
    writ.ground-check-test 190, writ.starved-test 180, writ.run-test 160, writ.quint-games-test 160,
    writ.proof-test 150, writ.compose-test 120, writ.prove-test 120,
    writ.behaviour-data-chain-test 110, writ.loop-test 110, writ.graph-test 100,
    writ.lean.clj-model-throws-test 100, writ.termination-test 100,
    writ.lean.clj-model-colls-test 80, writ.lean.clj-core-conformance-test 70})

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
    (let [[nm _ n] (parse-task t)] (quot (get seconds nm 60) n))))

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
  "The environment of a spread test process: env with JOLT_STACK_LIMIT at 1g unless env sets
  it. Jolt's default is 80% of the heap ceiling, and a runaway recursion takes minutes and
  most of the machine's memory to reach it (writ-83t)."
  [env]
  (merge {"JOLT_STACK_LIMIT" "1g"} env))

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
