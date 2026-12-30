(ns writ.spec.kernel-cache
  "The kernel's outcomes of a check, kept in the proof cache's directory and replayed
  (writ-x9d.5).

  writ.lean.clj-model.laws/check-laws starts each check from the same base session, so its
  outcome is a function of what it is given and what it reads: the laws (their props,
  statuses, lemmas and the proofs whose traces seed its scripts), the spec's types, the
  kernel's options and budget, a model check's certificates, the sources of the fns the
  models reach, and writ itself (the model, the translator, the kernel: writ-version, and
  the trusted base's pins). The cache keeps the last outcome of a spec and target under the
  sha256 of all that but the sources, with the sha256 of each source file the models were
  read from and of the files those require, the export in the entry. A later check with the same key and sources
  takes the outcome from the cache, and only after the kernel has checked it again:

    - each law and lemma the outcome says is kernel-checked has its theorems in the stored
      evidence, and every law of the evidence is one, in the order the check makes them,
      each certificate the outcome says is checked the evidence's, as the check states it;
    - writ.bundle.kernel/verify admits the stored export on top of Init, the definitions
      type-checked and every proof checked again, and holds each theorem to the conformance
      statement of its model, and each certificate to its system, as a bundle's verify does.

  An entry that fails either is refused, and the check runs as if there were none. A
  verdict that a law is not kernel-checked claims nothing, and is taken as stored. What a
  replay rests on beyond the kernel is what a bundle's does: that the export's models are
  the translation of the laws and the code, which the key stands for."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.evidence :as evidence]
            [writ.hash :as hash]
            [writ.source :as source]
            [writ.spec.prove :refer [spit-whole! writ-roots]]))

(def ^:private format-version 1)

;; ── The key ─────────────────────────────────────────────────────────────────────────────

(def volatile-keys
  "The keys of a law's result that its tests and timings give, and the marks of a proof
  taken from the proof cache, which the kernel does not read: a key with them would change
  with each run's seed, and between a check with a cold proof cache and one with a warm."
  #{:seed :test-ms :coverage :discarded :held :one-sided :trials :kernel :cached :replayed})

(defn canonical
  "x as data that prints the same whenever it is equal: maps and sets in a sorted order,
  records as maps, and what is not data (a fn, a generator's fn) as ::opaque, which its
  source, hashed with the sources, stands for."
  [x]
  (let [order #(sort-by hash/pr-full %)]
    (cond (or (nil? x) (boolean? x) (number? x) (string? x) (keyword? x) (symbol? x) (char? x)) x
          (map? x) (list* 'map (sort-by (comp hash/pr-full first) (map (fn [[k v]] [(canonical k) (canonical v)]) x)))
          (set? x) (list* 'set (order (map canonical x)))
          (vector? x) (mapv canonical x)
          (sequential? x) (apply list (map canonical x))
          :else ::opaque)))

(defn- pins
  "The trusted base's pinned sha256s (docs/trusted-base.edn beside a root writ is loaded
  from), or nil where writ is loaded without it."
  []
  (some (fn [root]
          (when (instance? java.io.File root)
            (let [f (io/file (.getParentFile (.getAbsoluteFile ^java.io.File root)) "docs" "trusted-base.edn")]
              (when (.exists f)
                (try (mapv (juxt :path :sha256) (:files (edn/read-string (slurp f))))
                     (catch Throwable _ nil))))))
        (writ-roots)))

(defn key-data
  "What a check's kernel outcome depends on, but the sources: the data its key is the hash
  of."
  [{:keys [spec-ns target writ-version results tenv assumes kopts]}]
  {:format format-version
   :spec spec-ns
   :target target
   :writ writ-version
   :pins (pins)
   :jolt (System/getProperty "jolt.version")
   :results (mapv #(canonical (apply dissoc % volatile-keys)) results)
   :tenv (canonical tenv)
   ;; the signatures the spec assumes: a law's host calls are read by them
   :assumes (canonical assumes)
   :kopts (canonical kopts)
   :limits ((requiring-resolve 'writ.lean.config/limits) kopts)
   :defmodels (canonical (source/registered))})

(defn cache-key [in] (hash/sha256 (hash/pr-full (key-data in))))

;; ── The sources ─────────────────────────────────────────────────────────────────────────

(defn- source-url [ns-sym] (source/source-url ns-sym))

(defn- writs?
  "Is url a file of a root writ is loaded from, which writ-version covers?"
  [url]
  (let [u (str url)]
    (boolean (some #(and (instance? java.io.File %)
                         (let [p (.getPath (.getAbsoluteFile ^java.io.File %))]
                           ;; a directory's file, or a jar's entry
                           (or (str/includes? u (str p "/writ/")) (str/includes? u (str p "!/writ/")))))
                   (writ-roots)))))

(defn- libs
  "The namespaces a libspec of a :require or :use names."
  [spec]
  (cond (symbol? spec) [spec]
        (and (sequential? spec) (= 'quote (first spec))) (libs (second spec))
        (and (sequential? spec) (symbol? (first spec)))
        (let [[p & more] spec]
          (if (or (empty? more) (keyword? (first more)))
            [p]
            (for [m more x (libs m)] (symbol (str p "." x)))))
        :else []))

(defn requires
  "The namespaces the source text of a namespace requires or uses, in its ns form and its
  top-level require and use calls; nil when it does not read."
  [text]
  (let [fs (source/try-read-forms (java.io.StringReader. text) {:load-ns? false})]
    (when-not (source/unreadable? fs)
      (reduce (fn [out f]
                (into out
                      (when (seq? f)
                        (case (first f)
                          ns (for [c (drop 2 f)
                                   :when (and (seq? c) (#{:require :use} (first c)))
                                   s (rest c) :when (not (keyword? s)) l (libs s)]
                               l)
                          (require use) (for [s (rest f) :when (not (keyword? s)) l (libs s)] l)
                          nil))))
              #{} fs))))

(defn sources
  "{ns sha256} of namespaces nss and the ones they require, transitively: the sha256 of each
  one's source file, nil for one with none (clojure.core: the Jolt version is in the key);
  writ's own files are left to writ-version. One that does not read is ::unreadable, which
  sources-now never answers: what it requires is unknown, so its entry is not replayed."
  [nss]
  (loop [todo (vec (distinct nss)) out {}]
    (if-let [n (first todo)]
      (if (contains? out n)
        (recur (subvec todo 1) out)
        (let [url (source-url n)]
          (if (or (nil? url) (writs? url))
            (recur (subvec todo 1) (assoc out n (when url :writ)))
            (let [text (slurp url)
                  reqs (requires text)]
              (recur (into (subvec todo 1) reqs)
                     (assoc out n (if reqs (hash/sha256 text) ::unreadable)))))))
      (into (sorted-map) out))))

(defn sources-now
  "The sources of manifest m as they are now, for its namespaces."
  [m]
  (into (sorted-map) (for [n (keys m)
                           :let [url (source-url n)]]
                       [n (cond (nil? url) nil
                                (writs? url) :writ
                                :else (hash/sha256 (slurp url)))])))

;; ── The entry ───────────────────────────────────────────────────────────────────────────

(defn- entry-file
  "The file of a spec and target's entry: the export in it, so a check writing it while
  another reads it leaves the one or the other whole."
  [dir spec-ns target]
  (io/file dir (str "kernel--" spec-ns "--" target ".edn")))

(defn entry-of
  "The cache entry of check-laws' outcome out under key k, its sources m."
  [k m out]
  {:format format-version
   :key k
   :sources m
   :kernel (mapv :kernel (:results out))
   :evidence (some-> (:evidence out) (dissoc :export))
   :lemmas (:lemmas out)
   :certificates (:certificates out)
   :export (:export out)})

(defn store!
  "Keep outcome out of a check, under key k and its sources m. Kept only when it reads back
  as itself."
  [dir spec-ns target k m out]
  (try
    (let [entry (entry-of k m out)
          text (hash/pr-full entry)]
      (when (= entry (edn/read-string text))
        (.mkdirs (io/file dir))
        (spit-whole! (entry-file dir spec-ns target) text)
        true))
    (catch Throwable _ nil)))

(defn- read-entry [dir spec-ns target]
  (let [f (entry-file dir spec-ns target)]
    (when (.exists f)
      (try (let [e (edn/read-string (slurp f))]
             {:entry e :export (when (map? e) (:export e))})
           (catch Throwable ex {:unreadable (ex-message ex)})))))

;; ── Replay ──────────────────────────────────────────────────────────────────────────────

(defn- checked-problem
  "Why the evidence's laws evs are not the results rs entry ks says are kernel-checked, in
  order, with as many theorems and the same assumption; or nil. what names them."
  [what rs ks evs]
  (let [want (for [[r k] (map vector rs ks) :when (= :kernel-checked (:status k))] [r k])]
    (cond
      (not (and (vector? evs) (every? map? evs))) (str "its " what " are not a vector of entries")
      (not= (mapv (comp :law first) want) (mapv :law evs))
      (str "its " what " kernel-checked are not the ones its evidence has")
      :else
      (first (for [[[r k] ev] (map vector want evs)
                   :when (not (and (vector? (:theorems ev))
                                   (= (:theorems k) (count (:theorems ev)))
                                   (= (:assumes k) (:assumes ev))))]
               (str "its evidence of " (:law r) " is not what its outcome says"))))))

(defn- certificates-problem
  "Why the certificates of entry are not the check's, certs, with the evidence the check
  states of the ones it says are checked; or nil."
  [{:keys [evidence certificates]} certs]
  (cond
    (and (some? certificates) (not (map? certificates))) "its certificates are not a map"
    (not= (set (map :key certs)) (set (keys certificates))) "its certificates are not the check's"
    (not= (vec (:certificates evidence))
          ((requiring-resolve 'writ.lean.clj-model.laws/certificate-evidence) certs certificates))
    "its certificates' evidence is not what its outcome says"
    (and (seq (:certificates evidence)) (empty? (:laws evidence))) "it has certificates and no laws"))

(defn entry-problem
  "Why entry, read with export, is not a replay of a check of results (lemmas among them)
  and the certificates certs (kopts' writ.lean.clj-model.laws/certificates) under key k
  with sources now; or nil. Everything but the kernel's check of the export."
  [{:keys [kernel evidence lemmas] :as entry} export results certs k now]
  (let [{ls true rs false} (group-by #(evidence/lemma? (first %)) (map vector results kernel))]
    (cond
      (not (map? entry)) "it is not an entry"
      (not= format-version (:format entry)) "it is of another format"
      (not= k (:key entry)) "its key is not the check's"
      (not= now (:sources entry)) "a source it was read from changed"
      (not (and (vector? kernel) (= (count kernel) (count results))
                (every? #(and (map? %) (#{:kernel-checked :not-checked} (:status %))) kernel)))
      "its outcome is not one entry per law"
      :else
      (or (checked-problem "laws" (map first rs) (map second rs) (vec (:laws evidence)))
          (checked-problem "lemmas" (map first ls) (map second ls) lemmas)
          (certificates-problem entry certs)
          (when (and (or (seq (:laws evidence)) (seq lemmas)) (not (string? export)))
            "its export is missing")))))

(defn- kernel-problem
  "Why the kernel does not check entry's evidence and lemmas in export, as a bundle's verify
  does (writ.bundle.kernel/verify), or nil."
  [{:keys [evidence lemmas]} export results]
  (let [laws (into (vec (:laws evidence)) lemmas)]
    (when (seq laws)
      (let [v (try ((requiring-resolve 'writ.bundle.kernel/verify)
                    (cond-> {:export export :laws laws}
                      (seq (:certificates evidence)) (assoc :certificates (:certificates evidence)))
                    (set (map :law results)))
                   (catch Throwable ex {:ok false :error :threw :detail (ex-message ex)}))]
        (cond (not (:ok v)) (str "the kernel refused it: " (pr-str (select-keys v [:error :detail])))
              (not= (mapv :law laws) (:kernel-checked v)) "the kernel checked other laws than it has")))))

(defn replay
  "check-laws' outcome for results from entry and export, or {:refused why}."
  [{:keys [kernel evidence lemmas certificates] :as entry} export results certs k now]
  (if-let [why (or (entry-problem entry export results certs k now)
                   (kernel-problem entry export results))]
    {:refused why}
    (cond-> {:results (mapv #(assoc %1 :kernel %2) results kernel)
             :evidence (when evidence (assoc evidence :export export))
             :export export
             :lemmas lemmas}
      (seq certificates) (assoc :certificates certificates))))

(defn check-laws
  "writ.lean.clj-model.laws/check-laws of spec-ns's results under tenv and kopts, run by
  (run) when the cache in dir (nil: none) holds no entry for them that the kernel checks
  again; the outcome with :cache {:status :hit}, {:status :miss}, {:status :refused :why s}
  or {:status :off}. in: {:spec-ns :target :writ-version :assumes}."
  [dir {:keys [spec-ns target] :as in} results tenv kopts run]
  (if-not dir
    (assoc (run) :cache {:status :off})
    (let [k (cache-key (assoc in :results results :tenv tenv :kopts kopts))
          certs (:writ.lean.clj-model.laws/certificates kopts)
          {:keys [entry export unreadable] :as stored} (read-entry dir spec-ns target)
          r (cond unreadable {:refused (str "it does not read: " unreadable)}
                  (and stored (= k (:key entry)))
                  (try (replay entry export results certs k (sources-now (:sources entry)))
                       (catch Throwable ex {:refused (str "it threw: " (ex-message ex))})))]
      (if (and r (not (:refused r)))
        (assoc r :cache {:status :hit})
        (let [out (run)]
          (store! dir spec-ns target k (sources (into [spec-ns target] (:sources out))) out)
          (assoc out :cache (if r {:status :refused :why (:refused r)} {:status :miss})))))))
