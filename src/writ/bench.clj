(ns writ.bench
  "A benchmark of the prover over a corpus of specs: which laws it proves,
  by which strategy, and at what cost in rewrites and time.

  Prover changes are judged against it, the way a metric over a dataset
  judges a program: `run` checks each spec with the proof cache off and
  :explain on, and makes one row per law the prover tried; `summary`
  aggregates them; `compare` lists the laws a change gained, lost, sped
  up or slowed down against a saved baseline.  A bench never writes the
  proof cache and never changes a check's results.

  From a shell, in a project whose :bench alias runs this namespace:

      jolt -M:bench test/writ/spec_demo            every *_spec.clj there
      jolt -M:bench my.app-spec other.spec         named spec namespaces
      jolt -M:bench --save bench/baseline.edn DIR  save the rows
      jolt -M:bench --baseline bench/baseline.edn DIR
      jolt -M:bench --tune '[{:depth 6} {:fuel 10000}]' DIR --held-out DIR2
                                                   compare configs of the prover
      jolt -M:bench --reuse DIR --held-out DIR2    compare ranked lemma reuse
      jolt -M:bench --jobs 1 DIR                   one spec at a time (the default
                                                   is one a processor)
      jolt -M:bench --kernel DIR                   also take each proved or tested law to
                                                   writ's kernel, and table what it checked
      jolt -M:bench --kernel-proved DIR            the same, the proved laws only
      jolt -M:bench --kernel-budget N DIR          the same, N heartbeats a law (default
                                                   writ.lean.config/*max-heartbeats*)
      jolt -M:bench --kernel-timeout MS DIR        the same, MS a law's wall-clock safety
                                                   stop (default 600000)"
  (:refer-clojure :exclude [compare])
  (:require [clojure.string :as str]
            [writ.hash :as hash]
            [jolt.fs :as fs]
            [writ.spec :as spec]
            [writ.spec.instrument :as instrument]))

(defn- attempt-name [a] (pr-str (:name a)))

(defn- row
  "One row for law result l of spec s."
  [s l]
  (let [as (:attempts l)
        win (first (filter #(= :proved (:outcome %)) as))]
    (cond-> {:spec s :law (:law l) :status (:status l)
             :proved? (= :proved (:status l))
             :winner (some-> win attempt-name)
             :by (let [n (:name win)] (if (vector? n) (first n) n))
             :fuel (reduce + 0 (keep :fuel as))
             :ms (reduce + 0 (keep :ms as))
             :test-ms (or (:test-ms l) 0)
             :attempts (mapv #(select-keys % [:name :outcome :fuel :ms]) as)}
      (:suggestion l) (assoc :suggestion (:suggestion l))
      (:kernel l) (assoc :kernel (select-keys (:kernel l) [:status :reason :detail :ms :charged-ms :heartbeats])))))

(defn- spec-rows
  "The rows of one spec's check: opts over :seed 1, :adequacy false, and
  :cache false, :explain true."
  [s opts]
  (let [r (try (spec/check s (merge {:seed 1 :adequacy false} opts {:cache false :explain true}))
               ;; a spec whose check throws (a demo of a rejected spec) has no rows; the
               ;; run goes on with the others
               (catch clojure.lang.ExceptionInfo ex
                 (if (:writ/error (ex-data ex))
                   (do (binding [*out* *err*] (println (str "skipped " s ": " (ex-message ex))))
                       {})
                   (throw ex))))]
    (vec (for [l (concat (:lemmas r) (:laws r))
               ;; the prover's corpus is the spec's own laws: a fn's
               ;; totality is proved by symbolic evaluation alone
               :when (and (seq (:attempts l)) (not (:totality l)))
               :let [result (row s (cond-> l (:lemma l) (assoc :law (:lemma l))))]]
           (cond-> result
             (:reuse r) (assoc :reuse (assoc (:reuse r) :spec s)))))))

(defn- touched
  "The namespaces a check of spec s may rebind fns of, or whose fns it
  runs while another check may have them rebound: its target, those its
  target's code calls, the namespaces its calls, flows and signatures name, and those
  of the specs it uses, transitively, and those of the fns it assumes,
  which are wrapped while its laws run.  writ's own, and clojure's and
  jolt's otherwise, are only read."
  [s]
  (let [e (get @spec/registry s)
        named (for [x (tree-seq coll? seq (dissoc e :uses))
                    :when (and (symbol? x) (namespace x))
                    :let [n (symbol (namespace x))]
                    :when (and (find-ns n)
                               (not (re-find #"^(clojure|jolt)\." (str n)))
                               (not (contains? '#{writ.spec writ.law writ.core} n)))]
                n)]
    (set (concat (when-let [t (:target e)] [t])
                 named
                 ;; what the target's code calls: another spec may assume, and
                 ;; wrap, one of those -- clojure.string/trim
                 (when-let [t (:target e)]
                   (for [gs (vals (try (spec/call-graph t) (catch Throwable _ {})))
                         g gs :when (namespace g)]
                     (symbol (namespace g))))
                 ;; an assumed fn is wrapped while the laws run, clojure's too
                 (keep #(when-let [n (some-> % namespace symbol)]
                          ;; by the namespace the spec's alias names
                          (or (some-> (get (try (ns-aliases s) (catch Throwable _ {})) n) ns-name) n))
                       (keys (:assumes e)))
                 (mapcat touched (:uses e))))))

(defn- wraps-shared?
  "Does a check of spec s wrap a fn of clojure's or jolt's, one it assumes or one the
  prelude signs that its code calls?  The wrapper holds every caller's code to the spec's
  signature while the check runs, whatever spec that code is another's target of, so no
  other check may run then: touched leaves those namespaces out, as every check reads them."
  [s]
  (let [assumed (keys (:assumes (try (instrument/entry s nil) (catch Throwable _ nil))))]
    (boolean (some #(and (qualified-symbol? %)
                         (re-find #"^(clojure|jolt)\." (namespace %))
                         (var? (instrument/assumed-var %)))
                   assumed))))

(defn- disjoint-units
  "specs in groups no two of which touch a namespace in common, each in
  the order given: checks in different groups share nothing, and may run
  at once."
  [specs]
  (let [ts (into {} (for [s specs] [s (touched s)]))
        ;; union-find over specs, joined through each namespace they touch
        parent (atom (zipmap specs specs))
        root (fn root [x] (let [p (get @parent x)] (if (= p x) x (root p))))
        owner (atom {})]
    (doseq [s specs, n (get ts s)]
      (if-let [o (get @owner n)]
        (let [a (root s) b (root o)] (when (not= a b) (swap! parent assoc a b)))
        (swap! owner assoc n s)))
    (vals (group-by root specs))))

(defn- in-workers
  "(mapv f units), the calls spread over n threads, each taking the next
  unit as it finishes one; the results in the order of units."
  [n f units]
  (let [units (vec units)
        next-i (atom -1)
        out (object-array (count units))
        work (fn [] (loop []
                      (let [i (swap! next-i inc)]
                        (when (< i (count units))
                          (aset out i (f (nth units i)))
                          (recur)))))]
    (run! deref (doall (repeatedly (min n (count units)) #(future (work)))))
    (vec out)))

(defn run
  "Check each spec namespace and return a row per law the prover tried:
  {:spec :law :status :proved? :winner :fuel :ms :attempts}.  opts go to
  writ.spec/check, over :cache false, :explain true, :adequacy false and
  :seed 1, so a run is the same run each time.

  The specs are checked :jobs at a time (one a processor by default),
  each check on one thread.  A check rebinds the fns of the namespaces it
  touches while it runs, so specs that touch one in common go to one
  worker, one after another; the rest share nothing, and the rows are
  those a run one at a time gives, in the same order.  A check that wraps
  a fn of clojure's or jolt's, which every check's code may call, runs
  after the others, alone.  Only :ms, time on
  a busy machine, may differ."
  ([specs] (run specs {}))
  ([specs opts]
   (let [jobs (or (:jobs opts) (.availableProcessors (Runtime/getRuntime)))
         opts (dissoc opts :jobs)
         ;; loaded one at a time: requiring is not done from many threads
         _ (doseq [s specs] (require s))]
     (if (<= jobs 1)
       (vec (mapcat #(spec-rows % opts) specs))
       (let [check-unit (fn [ss] (into {} (for [s ss] [s (spec-rows s (assoc opts :parallel false))])))
             ;; a unit with a check that wraps a fn every check reads runs after the others,
             ;; on its own
             {alone true together false} (group-by #(boolean (some wraps-shared? %))
                                                   (disjoint-units specs))
             done (in-workers jobs check-unit (sort-by #(- (count %)) together))
             by-spec (apply merge {} (concat done (map check-unit alone)))]
         (vec (mapcat by-spec specs)))))))

(defn- p95 [xs]
  (if (empty? xs) 0 (nth (vec (sort xs)) (min (dec (count xs)) (int (* 0.95 (count xs)))))))

(defn summary
  "The rows in aggregate: laws proved of those tried, total rewrites and
  time, the 95th percentile of a law's time, and how many laws each
  strategy won."
  [rows]
  {:laws (count rows)
   :proved (count (filter :proved? rows))
   :fuel (reduce + 0 (map :fuel rows))
   :ms (reduce + 0 (map :ms rows))
   :p95-ms (p95 (map :ms rows))
   :winners (into (sorted-map) (frequencies (keep :by rows)))})

(defn- slower? [a b] (and (> (:ms b) (* 1.5 (:ms a))) (> (- (:ms b) (:ms a)) 200)))

(defn compare
  "What changed from baseline rows to current rows: {:gained :lost
  :slower :faster :new :gone}, each a vector of [spec law] with the two
  times for a speed change."
  [baseline current]
  (let [k (juxt :spec :law)
        b (into {} (map (juxt k identity)) baseline)
        c (into {} (map (juxt k identity)) current)
        both (filter #(contains? b %) (keys c))]
    {:gained (vec (sort (filter #(and (:proved? (c %)) (not (:proved? (b %)))) both)))
     :lost (vec (sort (filter #(and (:proved? (b %)) (not (:proved? (c %)))) both)))
     :slower (vec (sort (for [x both :when (slower? (b x) (c x))] [x (:ms (b x)) (:ms (c x))])))
     :faster (vec (sort (for [x both :when (slower? (c x) (b x))] [x (:ms (b x)) (:ms (c x))])))
     :new (vec (sort (remove #(contains? b %) (keys c))))
     :gone (vec (sort (remove #(contains? c %) (keys b))))}))

(defn- reuse-metrics
  [rows]
  (let [reports (into {} (for [r rows :when (:reuse r)]
                           [(get-in r [:reuse :spec]) (:reuse r)]))
        citations (frequencies
                   (mapcat (fn [r]
                             (when-let [hint (get-in r [:suggestion :hint])]
                               (:use (nth hint 2))))
                           rows))]
    {:candidates (reduce + 0 (map :candidates (vals reports)))
     :lookups (reduce + 0 (map :lookups (vals reports)))
     :citations (into (sorted-map) citations)
     :quarantined (vec (distinct (mapcat :quarantined (vals reports))))}))

(defn- reuse-arm
  [specs opts reuse?]
  (let [options (assoc opts :suggest (assoc (if (map? (:suggest opts)) (:suggest opts) {})
                                            :reuse reuse?))
        rows (run specs options)]
    {:rows rows :summary (summary rows) :options options :metrics (reuse-metrics rows)}))

(defn- reuse-corpus
  [specs opts]
  (let [baseline (reuse-arm specs opts false)
        reused (reuse-arm specs opts true)
        keys-of (fn [arm] (set (map (juxt :spec :law) (:rows arm))))]
    {:baseline baseline
     :reuse reused
     :compare (compare (:rows baseline) (:rows reused))
     :same-workload? (= (keys-of baseline) (keys-of reused))}))

(defn reuse-comparison
  "Compare suggestion search without and with ranked reuse on identical
  tuning and held-out workloads.  Only the nested :reuse option differs."
  ([tune-specs held-out-specs] (reuse-comparison tune-specs held-out-specs {}))
  ([tune-specs held-out-specs opts]
   {:tune (reuse-corpus tune-specs opts)
    :held-out (reuse-corpus held-out-specs opts)}))

(defn reuse-report
  "A reuse comparison as text, including actual checked-proof citations."
  [result]
  (str/join
   "\n\n"
   (for [k [:tune :held-out]
         :let [{:keys [baseline reuse compare same-workload?]} (get result k)
               b (get-in baseline [:metrics :candidates])
               r (get-in reuse [:metrics :candidates])
               citations (get-in reuse [:metrics :citations])
               quarantined (get-in reuse [:metrics :quarantined])]]
     (str (name k) ": " (count (:gained compare)) " gained, " (count (:lost compare)) " lost"
          "; candidates " b " -> " r
          "; same workload " (boolean same-workload?)
          "\n  citations " (pr-str citations)
          "\n  quarantined " (pr-str (mapv :name quarantined))
          (when (seq (:lost compare))
            (str "\n  lost: " (str/join ", " (map (fn [[s l]] (str s "/" l)) (:lost compare)))))))))

(defn table
  "The rows as text, one line a law, and the summary under them."
  [rows]
  (let [line (fn [{:keys [spec law status winner fuel ms]}]
               (format "%-40s %-44s %-9s %8d %7d  %s" (str spec) (str law) (name status) fuel ms (or winner "")))
        {:keys [laws proved fuel ms p95-ms winners]} (summary rows)]
    (str (format "%-40s %-44s %-9s %8s %7s  %s" "spec" "law" "status" "fuel" "ms" "proved by") "\n"
         (str/join "\n" (map line rows))
         "\n\n" proved " of " laws " laws proved; " fuel " rewrites, " ms " ms (95% of laws under "
         p95-ms " ms)\nwon by: "
         (str/join ", " (for [[w n] winners] (str (name w) " " n))))))

(def ^:private kernel-reasons
  [:unsupported-type :unsupported-form :script-failed :budget :timeout :out-of-scope :axioms :throws :error])

(defn kernel-table
  "The rows of a --kernel run as text: per spec, the laws writ proved or
  tested that were taken to the kernel, how many of each writ's kernel
  checked, and the others by reason; then the totals."
  [rows]
  (let [taken (filter #(and (#{:proved :tested :unproved} (:status %)) (:kernel %)
                            (not= :not-proved (get-in % [:kernel :reason])))
                      rows)
        checked? #(= :kernel-checked (get-in % [:kernel :status]))
        fmt (str "%-44s %6s %6s %7s %7s" (apply str (repeat (count kernel-reasons) " %6s")))
        line (fn [spec rs]
               (let [by (frequencies (keep #(get-in % [:kernel :reason]) rs))
                     proved (filter :proved? rs)
                     tested (remove :proved? rs)]
                 (apply format fmt
                        (str spec) (count proved) (count tested)
                        (count (filter checked? proved)) (count (filter checked? tested))
                        (map #(get by % 0) kernel-reasons))))
        specs (distinct (map :spec taken))]
    (str (apply format fmt "spec" "proved" "tested" "k-prvd" "k-tstd"
                ["type" "form" "script" "budget" "time" "scope" "axioms" "throws" "error"])
         "\n"
         (str/join "\n" (for [s specs] (line s (filter #(= s (:spec %)) taken))))
         "\n" (line "total" taken)
         "\n(k-prvd, k-tstd: the proved and the tested laws writ's kernel checked; a tested"
         "\n law the kernel checks keeps writ's status)")))

(defn- show-compare [{:keys [gained lost slower faster new gone]}]
  (let [ks #(str/join ", " (map (fn [[s l]] (str s "/" l)) %))
        ts #(str/join ", " (map (fn [[[s l] a b]] (str s "/" l " " a "->" b "ms")) %))]
    (str "gained: " (ks gained) "\nlost: " (ks lost)
         "\nslower: " (ts slower) "\nfaster: " (ts faster)
         (when (seq new) (str "\nnew: " (ks new)))
         (when (seq gone) (str "\ngone: " (ks gone))))))

(defn tune
  "Run each candidate prover config -- a map over
  writ.prove/default-config -- on a tuning corpus and a held-out one, and
  compare it with the default there, law by law.  A candidate is worth
  adopting only if it loses no law on either corpus and costs less: the
  report says, for each, what it gained and lost, and its rewrites and
  time against the default's.  Returns [{:config :tune :held-out}], each
  corpus {:compare :fuel [default candidate] :ms [default candidate]}.
  opts go to run: :jobs, the specs checked at once."
  ([configs tune-specs held-out-specs] (tune configs tune-specs held-out-specs {}))
  ([configs tune-specs held-out-specs opts]
  (let [base {:tune (run tune-specs opts) :held-out (run held-out-specs opts)}]
    (vec (for [c configs
               :let [rows {:tune (run tune-specs (assoc opts :prover c))
                           :held-out (run held-out-specs (assoc opts :prover c))}]]
           (into {:config c}
                 (for [k [:tune :held-out]
                       :let [b (get base k) r (get rows k)
                             total #(reduce + 0 (map %1 %2))]]
                   [k {:compare (compare b r)
                       :fuel [(total :fuel b) (total :fuel r)]
                       :ms [(total :ms b) (total :ms r)]}])))))))

(defn tune-report
  "tune's result as text: one block a config, and whether it is safe."
  [results]
  (str/join "\n\n"
            (for [{:keys [config] :as r} results]
              (str (pr-str config)
                   (apply str (for [k [:tune :held-out]
                                    :let [{:keys [compare fuel ms]} (get r k)]]
                                (str "\n  " (name k) ": " (count (:gained compare)) " gained, "
                                     (count (:lost compare)) " lost; rewrites " (first fuel) " -> " (second fuel)
                                     ", ms " (first ms) " -> " (second ms)
                                     (when (seq (:lost compare))
                                       (str "\n    lost: " (str/join ", " (map (fn [[s l]] (str s "/" l)) (:lost compare))))))))
                   (let [safe? (every? #(empty? (get-in r [% :compare :lost])) [:tune :held-out])
                         cheaper? (every? #(let [[a b] (get-in r [% :fuel])] (<= b a)) [:tune :held-out])]
                     (str "\n  " (cond (not safe?) "loses laws: keep the default"
                                        cheaper? "loses nothing and costs no more: a candidate for the default"
                                        :else "loses nothing but costs more")))))))

(defn- path->ns
  "test/writ/spec_demo/sort_spec.clj -> writ.spec-demo.sort-spec, reading
  the path from its first directory under test/ or src/."
  [p]
  (-> (str p)
      (str/replace #"^(.*/)?(test|src)/" "")
      (str/replace #"\.clj$" "")
      (str/replace "_" "-")
      (str/replace "/" ".")
      symbol))

(defn specs-in
  "The spec namespaces of the *_spec.clj files in dir, sorted."
  [dir]
  (sort (map path->ns (fs/list-dir dir "*_spec.clj"))))

(def ^:private flag-args
  "Each flag: how many arguments it takes, and what it does to the flags given
  them and the names read so far."
  {"--save" [1 (fn [fl _ v] (assoc fl :save v))]
   "--baseline" [1 (fn [fl _ v] (assoc fl :baseline v))]
   "--tune" [1 (fn [fl _ v] (assoc fl :tune (read-string v)))]
   "--reuse" [0 (fn [fl _ _] (assoc fl :reuse true))]
   "--held-out" [0 (fn [fl ns _] (assoc fl :held-out (count ns)))]
   "--jobs" [1 (fn [fl _ v] (assoc fl :jobs (parse-long v)))]
   "--kernel" [0 (fn [fl _ _] (update fl :kernel #(or % {})))]
   "--kernel-proved" [0 (fn [fl _ _] (update fl :kernel assoc :attempt :proved))]
   "--kernel-budget" [1 (fn [fl _ v] (update fl :kernel assoc :max-heartbeats (parse-long v)))]
   "--kernel-timeout" [1 (fn [fl _ v] (update fl :kernel assoc :timeout-ms (parse-long v)))]})

(defn- parse-args
  "[flags names] of the command line."
  [args]
  (loop [as args, fl {}, ns []]
    (if-let [[n f] (get flag-args (first as))]
      (recur (drop (inc n) as) (f fl ns (second as)) ns)
      (if (empty? as) [fl ns] (recur (rest as) fl (conj ns (first as)))))))

(defn -main [& args]
  (let [[flags names] (parse-args args)
        specs-of (fn [names] (mapcat #(if (str/includes? % "/") (specs-in %) [(symbol %)]) names))]
    (when (:reuse flags)
      (let [n (or (:held-out flags) (count names))]
        (println (reuse-report (reuse-comparison (specs-of (take n names)) (specs-of (drop n names))
                                                 (select-keys flags [:jobs])))))
      (System/exit 0))
    (when-let [configs (:tune flags)]
      (let [n (or (:held-out flags) (count names))]
        (println (tune-report (tune configs (specs-of (take n names)) (specs-of (drop n names))
                                    (select-keys flags [:jobs])))))
      (System/exit 0))
    (let [specs (specs-of names)
          rows (run specs (select-keys flags [:jobs :kernel]))]
    (println (table rows))
    (when (:kernel flags)
      (println (str "\n" (kernel-table rows))))
    (when-let [f (:baseline flags)]
      (println (str "\nagainst " f ":\n" (show-compare (compare (read-string (slurp f)) rows)))))
    (when-let [f (:save flags)]
      (spit f (hash/pr-full (mapv #(dissoc % :attempts) rows)))
      (println (str "\nsaved " (count rows) " rows to " f)))
    (System/exit 0))))
