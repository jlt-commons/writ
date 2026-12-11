(ns writ.bundle
  "Self-contained, replay-only Writ proof evidence. A bundle may also name
  kernel evidence: theorems about writ's model of Clojure, in a file of
  their own next to the bundle, that writ.bundle.kernel admits again with
  writ's kernel. The bundle's :kernel is {:file name :sha256 hex :laws
  [law …]}: the evidence file's name (beside the bundle), the sha256 of
  its bytes and the laws it checks; the bundle's id covers it, so the
  evidence file can be neither swapped nor edited. Its :required [law …],
  when there is one, names the laws among them whose required proof is
  the kernel's alone (a fn's totality law writ only tested, under
  :require :total): those are met only when the evidence is checked
  again, so a bundle that names them fails without it."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.canonical :as canonical]
            [writ.hash :as hash]
            [writ.loop :as loop]
            [writ.proposition :as proposition]
            [writ.prove :as prover]
            [writ.spec.generated :as generated]
            [writ.spec.prove :as spec-prove]))

(def schema-version
  "2: a bundle carries :static, what its generated laws are made from again."
  2)

(defn artifact [evidence]
  (let [value (-> evidence
                  (select-keys [:spec :target :sources :static :context :contracts :dependencies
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

(defn- kernel-reference? [k]
  (and (map? k)
       (string? (:file k)) (seq (:file k))
       (not (re-find #"[/\\]" (:file k)))
       (string? (:sha256 k)) (re-matches #"[0-9a-f]{64}" (:sha256 k))
       (vector? (:laws k)) (seq (:laws k)) (every? symbol? (:laws k))
       (apply distinct? (:laws k))
       (or (not (contains? k :required))
           (let [req (:required k)]
             (and (vector? req) (seq req) (every? (set (:laws k)) req) (apply distinct? req))))))

(defn- valid-extras? [bundle]
  (and (map? (:sources bundle))
       (string? (get-in bundle [:sources :target]))
       (map? (:static bundle))
       (or (nil? (:runtime-evidence bundle)) (vector? (:runtime-evidence bundle)))
       (or (nil? (:kernel bundle)) (kernel-reference? (:kernel bundle)))))

(defn- valid-bundle? [bundle]
  (and (valid-header? bundle)
       (valid-context? bundle)
       (valid-laws? bundle)
       (valid-assumptions? bundle)
       (valid-extras? bundle)))

(declare verify*)

(defn- file-bytes [f]
  (let [out (java.io.ByteArrayOutputStream.)]
    (with-open [in (io/input-stream f)] (io/copy in out))
    (.toByteArray out)))

(defn kernel-evidence-file
  "The kernel evidence file of the bundle at path, named as the bundle's
  :kernel names it: beside the bundle."
  [path {:keys [file]}]
  (io/file (or (.getParentFile (.getAbsoluteFile (io/file path))) (io/file ".")) file))

(defn- kernel-checked
  "result with the laws evidence ev (read from file f) says writ's kernel
  checked, checked again, and the ones among them writ only tested and
  whose required proof is the kernel's; or the refusal."
  [bundle result ev f]
  ;; a law writ only tested is not one the bundle replays; the reference,
  ;; which the bundle's id covers, names it
  (let [ref (:kernel bundle)
        replayed (set (map :law (:laws bundle)))
        k ((requiring-resolve 'writ.bundle.kernel/verify) ev (into replayed (:laws ref)))
        checked (set (:kernel-checked k))]
    (cond
      (not (:ok k)) k

      (not-every? checked (:required ref))
      (failure :kernel-required-unverified
               {:laws (vec (remove checked (:required ref))) :reason :not-checked :file (str f)})

      :else
      (cond-> (assoc result :kernel-checked (:kernel-checked k)
                     :kernel-tested (vec (remove replayed (:kernel-checked k))))
        (:required ref) (assoc :kernel-required (:required ref))))))

(defn- verify-kernel
  "result with the laws the bundle's kernel evidence file f says writ's
  kernel checked, checked again (writ.bundle.kernel, loaded only for a
  bundle that names one), and :kernel-required the ones whose required
  proof that is; or the refusal. With no file to read, no law is
  reported checked, and :kernel-unverified says why; a bundle with
  :required laws then fails, since their requirement rests on the file."
  [bundle result f]
  (let [ref (:kernel bundle)
        unverified (fn [reason]
                     (if-let [req (:required ref)]
                       (failure :kernel-required-unverified
                                {:laws req :reason reason :file (some-> f str)})
                       (assoc result :kernel-checked []
                              :kernel-unverified {:laws (:laws ref) :reason reason
                                                  :file (some-> f str)})))]
    (if-not (and f (.isFile (io/file f)))
      (unverified (if f :evidence-missing :no-evidence-file))
      (let [bs (file-bytes f)]
        (if (not= (:sha256 ref) (hash/sha256-bytes bs))
          (failure :kernel-evidence-mismatch
                   {:file (str f) :expected (:sha256 ref) :actual (hash/sha256-bytes bs)})
          (let [ev (edn/read-string (String. bs "UTF-8"))]
            (if-not (and (map? ev) (vector? (:laws ev))
                         (= (set (:laws ref)) (set (map #(when (map? %) (:law %)) (:laws ev))))
                         (= (count (:laws ref)) (count (:laws ev))))
              (failure :kernel-evidence-mismatch
                       {:file (str f) :why "the evidence's laws are not the bundle's"})
              (kernel-checked bundle result ev f))))))))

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
  (let [args (merge (:context state) (:args entry))
        spec (get-in entry [:loop :spec])]
    (if-not (loop/replay (assoc (:loop entry)
                                :prop (:prop args)
                                :certificates (:certificates entry)))
      (failure :law-rejected {:law (:law entry) :reason "loop certificate did not replay"})
      ;; a measure proved as laws has no certificate here: the laws, one
      ;; per recur the loop's source has, must be in the bundle, each
      ;; stating what the loop regenerates, replayed like any other
      (let [expected (when (:deferred-termination spec)
                       (loop/deferred-laws (assoc (:loop entry) :prop (:prop args))))
            wrong (first (remove (fn [[n p]] (= p (get (:law-props state) n ::none))) expected))]
        (cond
          (and (:deferred-termination spec) (empty? expected))
          (failure :law-rejected {:law (:law entry)
                                  :reason "the loop's measure laws could not be regenerated"})

          wrong
          (failure :law-rejected {:law (:law entry)
                                  :reason (str "the loop's measure is proved by law " (first wrong)
                                               (if (contains? (:law-props state) (first wrong))
                                                 ", which the bundle states differently"
                                                 ", which the bundle does not hold"))})

          :else
          (record-law state entry (:prop args) (:assumptions-used entry) true))))))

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

(defn- expected-total-fns
  "The fns entry's law may take at their totality, made again as the
  check makes them: those its lemmas prove total, and a totality law's
  own fn (verify-generated has held a law named f:total to f's
  generated totality law)."
  [target entry]
  (when (get-in entry [:args :total])
    (let [[_ f] (re-matches #"(.+):total" (str (:law entry)))]
      (not-empty (spec-prove/total-fns target {:totality (some? f) :fn f}
                                       (get-in entry [:args :lemmas]))))))

(defn- verify-proof [state entry]
  (let [args (merge (:context state) (:args entry))
        lemmas (:lemmas args)
        total-fns (expected-total-fns (get-in state [:context :target]) entry)]
    (cond
      (not (lemmas-allowed? (:verified state) lemmas))
      (failure :unknown-lemma {:law (:law entry) :lemmas (mapv :name lemmas)})

      (not= total-fns (not-empty (get-in entry [:args :total-fns])))
      (failure :law-rejected {:law (:law entry)
                              :reason (str "law " (:law entry) " takes fns at their totality"
                                           " its lemmas and name do not give")
                              :expected total-fns :actual (get-in entry [:args :total-fns])})

      :else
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

(defn- law-props
  "What each law of the bundle states."
  [bundle]
  (into {} (map (fn [e] [(:law e) (or (get-in e [:args :prop]) (:prop e))])) (:laws bundle)))

(defn- generated-mismatch
  "The first law of the bundle that is not what the generated laws gen
  say, as a refusal, or nil. Each deferred termination law must be there,
  stating what the target's source gives; an :ensures or totality law
  need not be, but where it is it must state what the spec gives; and no
  other law may take a generated law's name."
  [bundle gen]
  (let [props (law-props bundle)
        expected (merge (:spec gen) (:deferred gen))
        refuse (fn [law why] (failure :generated-law-mismatch {:law law :reason why}))
        env (get-in bundle [:static :env])]
    (or (first (for [[n p] (:deferred gen)
                     :when (not= p (get props n ::none))]
                 (refuse n (if (contains? props n)
                             (str "law " n " does not state the termination law the target's source gives")
                             (str "law " n ", a termination law the target's source gives, is not in the bundle")))))
        (first (for [[n p] (:spec gen)
                     :when (and (contains? props n) (not= p (get props n)))]
                 (refuse n (str "law " n " does not state the law the spec gives"))))
        (first (for [e (:laws bundle)
                     :when (and (= :loop (:kind e))
                                (not= (:loop e) (get (:loops gen) (get-in e [:loop :spec :fn]))))]
                 (refuse (:law e) (str "law " (:law e) "'s loop is not the loop the target's source has"))))
        (first (for [n (keys props)
                     :when (and (not (contains? expected n))
                                (or (generated/generated-name? env n) (re-matches #".+:total" (str n))))]
                 (refuse n (str "law " n " takes the name of a generated law the source and spec do not give")))))))

(defn- source-text
  "The text of namespace ns's source on the classpath, or nil."
  [ns]
  (when ns
    (let [base (-> (name ns) (str/replace "-" "_") (str/replace "." "/"))]
      (some-> (or (io/resource (str base ".clj")) (io/resource (str base ".cljc"))) slurp))))

(defn- verify-sources
  "The bundle's sources held to the ones on the classpath: {:checked [k
  …] :unchecked [k …]}, k :target, :spec or :proof, those found and those
  not; or the refusal, when one found is not the source the bundle was
  made from (its sha256 is not the bundle's)."
  [bundle]
  (let [nss {:target (:target bundle) :spec (:spec bundle)
             :proof (get-in bundle [:static :env :writ.spec/proof :ns])}
        found (into {} (for [[k h] (sort-by key (:sources bundle))
                             :when h
                             :let [text (source-text (get nss k))]
                             :when text]
                         [k (hash/sha256 text)]))
        changed (first (filter (fn [[k h]] (not= h (get-in bundle [:sources k]))) found))]
    (if changed
      (failure :source-changed
               {:source (key changed) :ns (get nss (key changed))
                :reason (str "the source of " (get nss (key changed))
                             " is not the one the bundle was made from")})
      {:checked (vec (sort (keys found)))
       :unchecked (vec (sort (remove (set (keys found))
                                     (keep (fn [[k h]] (when h k)) (:sources bundle)))))})))

(defn- verify-generated
  "nil when the bundle's generated laws are the ones its target's source
  and spec give, made again by writ.spec.generated; else the refusal."
  [bundle]
  (let [gen (generated/regenerate (:static bundle)
                                  {:target (:target bundle) :spec-ns (:spec bundle)
                                   :source-hash (get-in bundle [:sources :target])
                                   :defs (keys (get-in bundle [:context :defs]))})]
    (if (:ok gen)
      (generated-mismatch bundle gen)
      gen)))

(defn- verify-laws [bundle dependencies assumptions contracts context]
  (let [initial {:ok true :laws []
                 :law-names (set (map :law (:laws bundle)))
                 ;; what each law of the bundle states
                 :law-props (law-props bundle)
                 :verified (into (:verified dependencies) assumptions)
                 :rules (:rules contracts)
                 :context context}
        result (reduce (fn [state entry]
                         (if-not (:ok state)
                           (reduced state)
                           (verify-law state entry)))
                       initial (:laws bundle))
        result (dissoc result :law-names :law-props)]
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
        (let [sources (verify-sources bundle)
              contracts (when-not (false? (:ok sources)) (verify-contracts bundle))]
          (cond
            (false? (:ok sources)) sources
            (not (:ok contracts)) contracts
            :else (or (verify-generated bundle)
                      (let [r (verify-laws bundle dependencies assumptions contracts context)]
                        (cond-> r
                          (:ok r) (assoc :sources-checked (:checked sources)
                                         :sources-unchecked (:unchecked sources)))))))))))

(defn verify
  "Replay the bundle at a path, or a bundle value, and check its kernel
  evidence again when it names some. {:ok true :laws […] …, and
  :kernel-checked […] for a bundle with kernel evidence, :kernel-tested
  the ones among them writ only tested, which the bundle does not replay,
  :kernel-required those whose required proof is the kernel's}
  or {:ok false
  :error k :detail d}. The evidence file is read from beside the bundle's
  path, or from opts :kernel-file (needed for a bundle value). A missing
  file fails nothing, but then no law is reported kernel-checked and
  :kernel-unverified says why, unless the bundle has :required laws,
  which then fail (:kernel-required-unverified); a file that is not the
  one the bundle names (its sha256 differs) is refused."
  ([path-or-bundle] (verify path-or-bundle {}))
  ([path-or-bundle opts]
   (try
     (let [path? (not (map? path-or-bundle))
           bundle (if path?
                    (edn/read-string (slurp path-or-bundle))
                    path-or-bundle)
           result (verify* bundle)
           result (if (and (:ok result) (:kernel bundle))
                    (verify-kernel bundle result
                                   (or (:kernel-file opts)
                                       (when path? (kernel-evidence-file path-or-bundle (:kernel bundle)))))
                    result)]
       (dissoc result :verified :rules :dependency-results :context))
     (catch Throwable e
       (failure :verification-error {:message (ex-message e)})))))
