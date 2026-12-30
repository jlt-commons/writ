(ns writ.lean.kernel-cache-test
  "The kernel's outcomes of a check, cached and replayed only once the kernel checks them
  again (writ.spec.kernel-cache, writ-x9d.5)."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.hash :as hash]
            [writ.lean.clj-model.laws :as kl]
            [writ.spec :as spec]
            [writ.spec.kernel-cache :as kc]
            [writ.spec-demo.kernel-lemmas]
            [writ.spec-demo.kernel-lemmas-proof]
            [writ.spec-demo.kernel-lemmas-spec]))

(def ^:private S 'writ.spec-demo.kernel-lemmas-spec)
(def ^:private T 'writ.spec-demo.kernel-lemmas)

(defn- temp-dir []
  (let [d (io/file (System/getProperty "java.io.tmpdir") (str "writ-kernel-cache-test-" (System/nanoTime)))]
    (.mkdirs d)
    d))

;; ── The key ─────────────────────────────────────────────────────────────────────────────

(def ^:private law
  {:law 'three-grades :status :proved :proof "by symbolic evaluation"
   :prop '(forall [x Int] (<= 0 (writ.spec-demo.kernel-lemmas/grade x)))
   :seed 1 :test-ms 3 :trials 100 :coverage {}})

(def ^:private in
  {:spec-ns S :target T :writ-version "v1" :results [law] :tenv {} :kopts {}})

(deftest each-input-changes-the-key
  (let [k (kc/cache-key in)]
    (testing "the same inputs, the same key; a run's seed, trials and timings do not change it"
      (is (= k (kc/cache-key in)))
      (is (= k (kc/cache-key (assoc in :results [(assoc law :seed 2 :test-ms 9 :trials 1000 :coverage {'x 1})]))))
      (is (= k (kc/cache-key (assoc in :results [(assoc law :cached true :replayed true)])))))
    (testing "the key changes with"
      (doseq [[what in'] [["the law" (assoc-in in [:results 0 :prop] '(forall [x Int] (<= 1 (writ.spec-demo.kernel-lemmas/grade x))))]
                          ["writ's status of it" (assoc-in in [:results 0 :status] :tested)]
                          ["its hint, writ's proof" (assoc-in in [:results 0 :proof] "by induction on x")]
                          ["a lemma it may cite" (update in :results conj {:law 'in-range :lemma true :status :proved
                                                                           :prop '(forall [x Int] (<= 0 x))})]
                          ["the budget" (assoc in :kopts {:max-heartbeats 1000})]
                          ["the script's options" (assoc in :kopts {:attempt :proved})]
                          ["the timeout" (assoc in :kopts {:timeout-ms 5})]
                          ["writ, the model and the kernel" (assoc in :writ-version "v2")]
                          ["the spec's types" (assoc in :tenv {'Grade {:arity 0 :params [] :ctors {}}})]
                          ["the signatures it assumes" (assoc in :assumes {'Math/abs '{:params [Double] :ret Double}})]
                          ["the certificates" (assoc in :kopts {:writ.lean.clj-model.laws/certificates [{:key 'inv :G "G"}]})]]]
        (is (not= k (kc/cache-key in')) what)))
    (testing "a map's order does not change it, nor a fn in the types"
      (is (= (kc/cache-key (assoc in :tenv {:a 1 :b {:pred inc}}))
             (kc/cache-key (assoc in :tenv (array-map :b {:pred dec} :a 1))))))))

(deftest a-check-keys-the-sources-the-models-read
  (testing "a namespace's requires, prefix lists and top-level requires among them"
    (is (= '#{a.b c.d c.e f g.h}
           (kc/requires "(ns x (:require [a.b :as b] (c d [e :as e]) f)) (require '[g.h :as h])"))))
  (testing "the target's source by its sha256, writ's own left to writ-version"
    (let [m (kc/sources [S T])]
      (is (= 64 (count (get m T))))
      (is (= 64 (count (get m S))))
      (is (= :writ (get m 'writ.spec)))
      (is (= m (kc/sources-now m))))))

(deftest a-source-that-does-not-read-is-never-current
  ;; what it requires is unknown, so a change there could not be seen
  (let [dir (temp-dir)
        file (fn [n text] (let [f (io/file dir n)] (spit f text) (.toURL (.toURI f))))
        good (file "good.clj" "(ns good)")
        bad (file "bad.clj" "(ns bad (:require [good]))\n(def x")]
    (with-redefs [kc/source-url {'good good 'bad bad}]
      (let [m (kc/sources ['good])]
        (is (= m (kc/sources-now m))))
      (let [m (kc/sources ['bad])]
        (is (contains? m 'bad))
        (is (not= m (kc/sources-now m)))))))

;; ── Replay ──────────────────────────────────────────────────────────────────────────────

(def ^:private opts {:seed 42 :adequacy false :kernel {:max-heartbeats 200000}})

(defn- kernel-of [r] (mapv (juxt :law #(dissoc (:kernel %) :ms :charged-ms)) (:laws r)))

(defn- entry-file [dir] (io/file dir (str "kernel--" S "--" T ".edn")))

(defn- runs
  "[report, how many times the kernel ran] of a check of S over cache dir."
  [dir]
  (let [n (atom 0)
        f @#'kl/check-laws]
    (with-redefs [kl/check-laws (fn [& args] (swap! n inc) (apply f args))]
      [(spec/check S (assoc opts :cache-dir (str dir))) @n])))

(deftest a-second-check-replays-the-kernel-outcome
  (let [dir (temp-dir)
        [cold n0] (runs dir)
        [warm n1] (runs dir)]
    (testing "the first check runs the kernel and keeps its outcome"
      (is (= {:status :miss} (:kernel-cache cold)))
      (is (= 1 n0))
      (is (.exists (entry-file dir))))
    (testing "the second takes it from the cache, the kernel's check of it again aside"
      (is (= {:status :hit} (:kernel-cache warm)))
      (is (zero? n1)))
    (testing "with the same verdicts and evidence"
      (is (seq (filter #(= :kernel-checked (get-in % [:kernel :status])) (:laws cold))))
      (is (= (mapv (juxt :law :kernel) (:laws cold)) (mapv (juxt :law :kernel) (:laws warm))))
      (is (= (:kernel cold) (:kernel warm)))
      (is (= (:writ.spec/kernel-evidence cold) (:writ.spec/kernel-evidence warm)))
      (is (= (:ok cold) (:ok warm))))
    (testing "an entry tampered with is refused, and the kernel runs again"
      (let [entry (edn/read-string (slurp (entry-file dir)))
            export (:export entry)
            tamper! (fn [e x] (spit (entry-file dir) (hash/pr-full (assoc e :export x))))
            again (fn [] (let [[r n] (runs dir)] (tamper! entry export) [r n]))]
        (testing "an export cut short"
          (tamper! entry (subs export 0 (quot (count export) 2)))
          (let [[r n] (again)]
            (is (= :refused (get-in r [:kernel-cache :status])))
            (is (= 1 n))
            (is (= (kernel-of cold) (kernel-of r)))))
        (testing "a proof in the export replaced: its theorem proved by another's proof"
          (let [lines (str/split-lines export)
                ;; the export's last theorem's proof term index swapped for another's
                forged (str/join "\n" (map #(cond-> % (str/includes? % "\"thm\"")
                                                (str/replace #"\"value\":\s*(\d+)" (fn [[_ v]] (str "\"value\":" (max 0 (dec (parse-long v)))))))
                                           lines))]
            (is (not= export forged))
            (tamper! entry forged)
            (let [[r n] (again)]
              (is (= :refused (get-in r [:kernel-cache :status])))
              (is (= 1 n)))))
        (testing "a theorem the export does not state"
          (tamper! (update-in entry [:evidence :laws 0 :theorems 0 :name] str "x") export)
          (let [[r n] (again)]
            (is (= :refused (get-in r [:kernel-cache :status])))
            (is (re-find #"kernel refused" (get-in r [:kernel-cache :why])))
            (is (= 1 n))))
        (testing "a law said kernel-checked that the evidence does not have"
          (tamper! (update entry :evidence assoc :laws []) export)
          (let [[r n] (again)]
            (is (= :refused (get-in r [:kernel-cache :status])))
            (is (= 1 n))))
        (testing "a source changed since"
          (tamper! (assoc-in entry [:sources T] (apply str (repeat 64 "0"))) export)
          (let [[r n] (again)]
            (is (= :refused (get-in r [:kernel-cache :status])))
            (is (= "a source it was read from changed" (get-in r [:kernel-cache :why])))
            (is (= 1 n))))
        (testing "sources that are not a manifest"
          (tamper! (assoc entry :sources [1 2]) export)
          (let [[r n] (again)]
            (is (= :refused (get-in r [:kernel-cache :status])))
            (is (= 1 n))))
        (testing "untouched, it is taken again"
          (let [[r n] (runs dir)]
            (is (= {:status :hit} (:kernel-cache r)))
            (is (zero? n))))))
    (testing "another budget misses"
      (let [n (atom 0) f @#'kl/check-laws
            r (with-redefs [kl/check-laws (fn [& args] (swap! n inc) (apply f args))]
                (spec/check S (assoc opts :cache-dir (str dir) :kernel {:max-heartbeats 200001})))]
        (is (= {:status :miss} (:kernel-cache r)))
        (is (= 1 @n))))
    (testing ":cache false keeps none"
      (is (= {:status :off} (:kernel-cache (spec/check S (assoc opts :cache false))))))))

(deftest a-verdict-is-held-to-the-evidence
  (let [results [{:law 'a :status :proved} {:law 'b :status :tested} {:law 'l :lemma true :status :proved}]
        checked {:status :kernel-checked :theorems 1}
        ev {:laws [{:law 'a :theorems [{:name "a.conforms" :model "a.clj" :codecs []}]}]}
        entry {:format 1 :key "k" :sources {} :kernel [checked {:status :not-checked :reason :budget} checked]
               :evidence ev :lemmas [{:law 'l :theorems [{:name "l.conforms" :model "l.clj" :codecs []}]}]}
        problem #(kc/entry-problem % "export" results nil "k" {})]
    (is (nil? (problem entry)))
    (testing "a law not checked said checked"
      (is (some? (problem (assoc-in entry [:kernel 1] checked)))))
    (testing "a lemma said checked with no theorems kept"
      (is (some? (problem (assoc entry :lemmas [])))))
    (testing "another number of theorems"
      (is (some? (problem (assoc-in entry [:kernel 0 :theorems] 2)))))
    (testing "an assumption dropped"
      (is (some? (problem (assoc-in entry [:kernel 0 :assumes] "plain rest")))))
    (testing "a certificate said checked that the check does not have"
      (is (some? (problem (assoc entry :certificates {'inv {:status :kernel-checked}})))))
    (testing "no export"
      (is (some? (kc/entry-problem entry nil results nil "k" {}))))
    (testing "another key"
      (is (some? (kc/entry-problem entry "export" results nil "k2" {}))))))
