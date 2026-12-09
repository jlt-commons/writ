(ns writ.bundle
  "Self-contained, replay-only Writ proof evidence. A bundle may also carry
  kernel evidence (:kernel): theorems about writ's model of Clojure that
  writ.bundle.kernel admits again with writ's kernel."
  (:require [clojure.edn :as edn]
            [writ.canonical :as canonical]
            [writ.loop :as loop]
            [writ.proposition :as proposition]
            [writ.prove :as prover]))

(def schema-version 1)

(defn artifact [evidence]
  (let [value (-> evidence
                  (select-keys [:spec :target :sources :context :contracts :dependencies
                                :laws :assumptions :runtime-evidence :kernel])
                  (assoc :writ.bundle/schema-version schema-version))]
    (assoc value :id (canonical/content-id value))))

(defn- failure [error detail]
  {:ok false :error error :detail detail})

(defn- verify-contracts [bundle]
  (let [evidence (:contracts bundle)
        inputs (merge (select-keys (:context bundle) [:defs :tenv :sigs])
                      (select-keys evidence [:traces]))
        result (prover/prove-contracts (assoc inputs :replay-only true))
        expected (set (keys (:traces evidence)))
        actual (set (keys (:traces result)))
        assumed-rules (prover/contract-rules (get-in bundle [:context :tenv])
                                             (get-in bundle [:assumptions :sigs]))]
    (if (or (seq (:replay-errors result)) (not= expected actual))
      (failure :contracts-rejected {:expected expected :actual actual
                                    :errors (:replay-errors result)})
      {:ok true :rules (into (:rules result) assumed-rules)
       :count (count (:rules result))})))

(defn- lemmas-allowed? [allowed lemmas]
  (every? (fn [{:keys [name prop]}]
            (when-let [earlier (get allowed name)]
              (= prop (:prop earlier))))
          lemmas))

(defn- law-entry? [entry]
  (and (map? entry)
       (symbol? (:law entry))
       (case (:kind entry)
         :proof (and (map? (:args entry)) (some? (:trace entry)))
         :loop (and (map? (:args entry)) (map? (:loop entry)) (map? (:certificates entry)))
         :alias (and (some? (:of entry)) (some? (:prop entry)))
         false)
       (vector? (:assumptions-used entry))))

;; valid-bundle? checks the bundle's shape one section at a time, so a
;; replay never reads a field of the wrong type.

(defn- valid-header? [bundle]
  (and (map? bundle)
       (= schema-version (:writ.bundle/schema-version bundle))
       (string? (:id bundle))
       (symbol? (:spec bundle))
       (symbol? (:target bundle))))

(defn- valid-context? [bundle]
  (and (map? (:context bundle))
       (every? #(map? (get-in bundle [:context %])) [:defs :tenv :own :sigs])
       (map? (:contracts bundle))
       (map? (get-in bundle [:contracts :traces]))))

(defn- valid-laws? [bundle]
  (and (vector? (:dependencies bundle))
       (every? map? (:dependencies bundle))
       (vector? (:laws bundle))
       (every? law-entry? (:laws bundle))
       (= (count (:laws bundle)) (count (distinct (map :law (:laws bundle)))))))

(defn- valid-assumptions? [bundle]
  (and (map? (:assumptions bundle))
       (map? (get-in bundle [:assumptions :sigs]))
       (vector? (get-in bundle [:assumptions :lemmas]))
       (every? #(and (map? %) (symbol? (:name %)) (some? (:prop %)))
               (get-in bundle [:assumptions :lemmas]))))

(defn- valid-extras? [bundle]
  (and (or (nil? (:sources bundle)) (map? (:sources bundle)))
       (or (nil? (:runtime-evidence bundle)) (vector? (:runtime-evidence bundle)))
       (or (nil? (:kernel bundle)) (map? (:kernel bundle)))))

(defn- valid-bundle? [bundle]
  (and (valid-header? bundle)
       (valid-context? bundle)
       (valid-laws? bundle)
       (valid-assumptions? bundle)
       (valid-extras? bundle)))

(declare verify*)

(defn- verify-kernel
  "result with the laws of bundle's kernel section that writ's kernel
  checks again (writ.bundle.kernel, loaded only for a bundle that has
  one), or the refusal."
  [bundle result]
  (let [k ((requiring-resolve 'writ.bundle.kernel/verify)
           (:kernel bundle) (set (map :law (:laws bundle))))]
    (if (:ok k)
      (assoc result :kernel-checked (:kernel-checked k))
      k)))

(defn- record-law
  "Add a law that checked out to the verified set, noting it as replayed
  unless it is an alias of an earlier one."
  [state entry prop assumptions replayed?]
  (cond-> (assoc-in state [:verified (:law entry)]
                    {:name (:law entry) :prop prop :assumptions-used assumptions})
    replayed? (update :laws conj {:law (:law entry) :status :replayed})))

(defn- verify-alias [state entry]
  (let [earlier (get (:verified state) (:of entry))]
    (cond
      (not (and earlier (proposition/alpha= (:prop entry) (:prop earlier))))
      (failure :alias-rejected {:law (:law entry) :of (:of entry)})

      (not= (set (:assumptions-used entry)) (set (:assumptions-used earlier)))
      (failure :assumptions-mismatch
               {:law (:law entry)
                :expected (:assumptions-used entry)
                :actual (:assumptions-used earlier)})

      :else
      (record-law state entry (:prop entry) (:assumptions-used earlier) false))))

(defn- verify-loop-law [state entry]
  (let [args (merge (:context state) (:args entry))]
    (if-not (loop/replay (assoc (:loop entry)
                                :prop (:prop args)
                                :certificates (:certificates entry)))
      (failure :law-rejected {:law (:law entry) :reason "loop certificate did not replay"})
      (record-law state entry (:prop args) (:assumptions-used entry) true))))

(defn- replay-proof
  "Replay a proof entry's trace; the prover's result and the assumptions its
  lemmas carry in."
  [{:keys [verified rules]} entry args]
  (let [result (prover/prove-law
                (assoc args :contracts rules :replay (:trace entry)
                       :replay-only true :refutes? nil))]
    [result (vec (sort (into (set (:assumptions-used result))
                             (mapcat :assumptions-used
                                     (keep verified (:lemmas result))))))]))

(defn- verify-proof [state entry]
  (let [args (merge (:context state) (:args entry))
        lemmas (:lemmas args)]
    (if-not (lemmas-allowed? (:verified state) lemmas)
      (failure :unknown-lemma {:law (:law entry) :lemmas (mapv :name lemmas)})
      (let [[result assumptions] (replay-proof state entry args)]
        (cond
          (not (and (:proved result) (:replayed result)))
          (failure :law-rejected {:law (:law entry) :result result})

          (not= (set (:assumptions-used entry)) (set assumptions))
          (failure :assumptions-mismatch
                   {:law (:law entry)
                    :expected (:assumptions-used entry)
                    :actual assumptions})

          :else
          (record-law state entry (:prop args) assumptions true))))))

(defn- verify-law [state entry]
  (case (:kind entry)
    :alias (verify-alias state entry)
    :loop (verify-loop-law state entry)
    :proof (verify-proof state entry)
    (failure :unknown-law-kind {:law (:law entry) :kind (:kind entry)})))

(defn- qualify-lemmas
  "A dependency's verified lemmas, bare names qualified by its spec."
  [dependency verified]
  (into {}
        (map (fn [[name lemma]]
               [(if (namespace name)
                  name
                  (symbol (str (:spec dependency)) (str name)))
                lemma]))
        verified))

(defn- verify-dependencies [bundle]
  (reduce (fn [state dependency]
            (let [result (verify* dependency)]
              (if-not (:ok result)
                (reduced result)
                (-> state
                    (update :dependency-results conj result)
                    (update :verified merge (qualify-lemmas dependency (:verified result)))))))
          {:ok true :dependency-results [] :verified {}}
          (:dependencies bundle)))

(defn- assumed-lemmas [bundle]
  (reduce (fn [m {:keys [name prop]}]
            (assoc m name {:name name :prop prop :assumption true
                           :assumptions-used
                           [(str "assume." (:spec bundle) "/" name)]}))
          {}
          (get-in bundle [:assumptions :lemmas])))

(defn- replay-context [bundle]
  (assoc (:context bundle)
         :spec-ns (:spec bundle)
         :assumption-contracts
         (into {}
               (for [[q sig] (get-in bundle [:assumptions :sigs])
                     r (prover/contract-rules (get-in bundle [:context :tenv]) {q sig})]
                 [(:name r) q]))
         :assumption-lemmas
         (set (map :name (get-in bundle [:assumptions :lemmas])))))

(defn- verify-laws [bundle dependencies assumptions contracts context]
  (let [initial {:ok true :laws []
                 :verified (into (:verified dependencies) assumptions)
                 :rules (:rules contracts)
                 :context context}
        result (reduce (fn [state entry]
                         (if-not (:ok state)
                           (reduced state)
                           (verify-law state entry)))
                       initial (:laws bundle))]
    (if (:ok result)
      (assoc result :contracts (:count contracts)
             :assumptions (:assumptions bundle))
      result)))

(defn- verify* [bundle]
  (if-not (and (valid-bundle? bundle)
               (= (:id bundle) (canonical/content-id (dissoc bundle :id))))
    (failure :invalid-bundle
             {:schema (:writ.bundle/schema-version bundle)
              :expected-id (canonical/content-id (dissoc bundle :id))
              :actual-id (:id bundle)})
    (let [dependencies (verify-dependencies bundle)
          assumptions (assumed-lemmas bundle)
          context (replay-context bundle)]
      (if-not (:ok dependencies)
        dependencies
        (let [contracts (verify-contracts bundle)]
          (if-not (:ok contracts)
            contracts
            (let [result (verify-laws bundle dependencies assumptions contracts context)]
              (if (and (:ok result) (:kernel bundle))
                (verify-kernel bundle result)
                result))))))))

(defn verify [path-or-bundle]
  (try
    (let [bundle (if (map? path-or-bundle)
                   path-or-bundle
                   (edn/read-string (slurp path-or-bundle)))
          result (verify* bundle)]
      (dissoc result :verified :rules :dependency-results))
    (catch Throwable e
      (failure :verification-error {:message (ex-message e)}))))
