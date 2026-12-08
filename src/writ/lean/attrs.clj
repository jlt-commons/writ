(ns writ.lean.attrs
  "Lean's declaration attributes the meta layer and instance synthesis read, as environment
  extensions (Lean's EnvironmentExtension).  The kernel export carries types and values only, so
  the attributes come from a separate corpus, one JSON row per attribute, from the toolchain that
  produced the export (resources/writ/lean/init-attrs.ndjson.gz for the Init writ ships):
    class             -> :classes             (Lean classExtension; name strings)
    reducibility      -> :reducibility-status (name string -> Lean ReducibilityStatus string)
    default-instance  -> :default-instances   (class string -> [[instance prio] ...], latest first)
    unification-hint  -> :unification-hints   (meta/add-unification-hint-entry)
  and Lean's @[instance] table (resources/writ/lean/init-instances.tsv.gz) -> :instances.
  Rows of other kinds (simp, extern, ...) are read and ignored here.  Only rows whose names are
  constants of the env are kept, so a corpus dumped from a larger Init serves a smaller one.

  Ported from Ansatz's src/ansatz/attrs.clj (import-attr-tuples) and the metadata part of
  src/ansatz/core.clj (prepare-proof-session) (Apache 2.0).  See NOTICE."
  (:require [clojure.data.json :as json]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.lean.env :as env]
            [writ.lean.matchers :as matchers]
            [writ.lean.meta :as meta]
            [writ.lean.name :as name]
            [writ.lean.tactic.instance :as inst]))

(def ^:private kind->ext
  {"class" :classes
   "reducibility" :reducibility-status
   "default-instance" :default-instances
   "unification-hint" :unification-hints})

(def ^:private reducibility-statuses
  #{"reducible" "semireducible" "irreducible" "instanceReducible" "implicitReducible"})

(def ^:private max-priority 4294967295)

(defn- row->tuple
  "A JSON attribute row -> [kind name target prio], or nil for a kind not read here.  A row of a
  kind read here that is malformed fails."
  [line]
  (let [{:strs [kind name target prio status] :as row} (json/read-str line)
        valid-name? #(and (string? %) (not (str/blank? %)))]
    (when (contains? kind->ext kind)
      (when-not (and (valid-name? name)
                     (case kind
                       "reducibility" (contains? reducibility-statuses status)
                       "default-instance" (and (valid-name? target) (integer? prio) (<= 0 prio max-priority))
                       true))
        (throw (ex-info "invalid attribute row" {:row row})))
      [kind name (if (= "reducibility" kind) status target) prio])))

(defn parse-attr-lines
  "JSON attribute lines -> tuples [kind name target prio] of the kinds read here."
  [lines]
  (into [] (comp (remove str/blank?) (keep row->tuple)) lines))

(defn import-attr-tuples
  "[env' stats]: `env` with the attribute tuples loaded into their extensions, keeping only names
  `present?` says are constants (default: env/lookup).  `stats` counts the rows loaded per
  extension, plus :skipped."
  [env tuples {:keys [present?]}]
  (let [present? (or present? (fn [n] (some? (env/lookup env (name/from-string n)))))]
    (reduce (fn [[e stats] [k n target prio]]
              (let [ext (kind->ext k)]
                (if (present? n)
                  [(case k
                     "unification-hint" (meta/add-unification-hint-entry e n)
                     ;; Meta/Instances.lean addDefaultInstanceEntry: cons onto the class's list
                     "default-instance" (env/update-extension e ext {} update target #(into [[n (long prio)]] %))
                     "reducibility" (env/update-extension e ext {} assoc n target)
                     (env/update-extension e ext #{} conj n))
                   (update stats ext (fnil inc 0))]
                  [e (update stats :skipped (fnil inc 0))])))
            [env {}]
            tuples)))

(def ^:private bundled-attrs-resource "writ/lean/init-attrs.ndjson.gz")

(defn bundled-attrs
  "The tuples of the bundled Init attribute corpus."
  []
  (let [res (or (io/resource bundled-attrs-resource)
                (throw (ex-info "bundled attributes missing from the classpath"
                                {:resource bundled-attrs-resource})))]
    (with-open [in (java.util.zip.GZIPInputStream. (io/input-stream res))]
      (parse-attr-lines (str/split-lines (slurp in))))))

(defn with-bundled-metadata
  "`env` (an Init environment) with Lean's bundled Init metadata, as a proof session has it: the
  attributes, Init's matcher metadata as `:matcher-info` (writ.lean.matchers), the instance
  registry as `:instances`, and the registry's classes added to `:classes` (an instance's class
  is a class whether or not the corpus has its row)."
  [env]
  (let [present? (fn [n] (some? (env/lookup env (name/from-string n))))
        [env _] (import-attr-tuples env (bundled-attrs) {:present? present?})
        env (matchers/install env (into {} (filter (fn [[n _]] (present? n))) (matchers/bundled-matchers)))
        index (inst/load-bundled-instances {:present? present?})]
    (-> env
        (env/with-extension :instances index)
        (env/with-extension :classes (into (env/get-extension env :classes #{})
                                           (map name/->string) (keys index))))))
