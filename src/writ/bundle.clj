(ns writ.bundle
  "Writ proof evidence, checked against the spec it is about. verify holds
  the sources a bundle names to the classpath, loads the spec, makes every
  law a check of it runs with the check's own code and holds the bundle's
  laws, statuses and proof arguments to them, checks each assumption the
  bundle says held again (reporting it :trusted: trials are not proof),
  verifies the bundle of each nested spec a law relies on with it, then
  replays each proof without search. A proof's hint, fuel and cited
  lemmas are search guidance and are not compared with a fresh check:
  replay searches nothing, and each cited lemma must itself be verified.
  Loading the spec runs project code, as a check does. A
  bundle may also name
  kernel evidence: theorems about writ's model of Clojure, in a file of
  their own next to the bundle, that writ.bundle.kernel admits again with
  writ's kernel. The bundle's :kernel is {:file name :sha256 hex :laws
  [law …]} (and :shell-laws [law …] when shell laws were kernel-checked):
  the evidence file's name (beside the bundle), the sha256 of its bytes
  and the laws it checks; the bundle's id covers it, so the evidence file
  can be neither swapped nor edited. Its :required [law …],
  when there is one, names the laws among them whose required proof is
  the kernel's (a law held to :require :kernel, or a fn's totality law
  writ only tested, under :require :total): those are met only when the evidence is checked
  again, so a bundle that names them fails without it."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.canonical :as canonical]
            [writ.evidence :as evidence]
            [writ.hash :as hash]
            [writ.loop :as loop]
            [writ.proposition :as proposition]
            [writ.prove :as prover]
            [writ.arity :as arity]
            [writ.spec.prove :as spec-prove]))

(def schema-version
  "4: verify loads the spec and holds the bundle's laws, every one, to
  the laws a check of it runs; the bundle carries every source it loads
  by its sha256 (:sources), what the check said of each law (:statuses),
  the bundle of each nested spec whose interface a law relies on
  (:nested), and how each assumption law that held was tried
  (:assumption-trials), so verify can try it again."
  4)

(defn artifact [evidence]
  (let [value (-> evidence
                  (select-keys [:spec :target :proof :depth :sources :statuses :context :contracts
                                :dependencies :nested :laws :assumptions :assumption-trials
                                :runtime-evidence :kernel])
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
       (symbol? (:target bundle))
       (or (false? (:proof bundle)) (symbol? (:proof bundle)))
       (or (not (contains? bundle :depth)) (nat-int? (:depth bundle)))))

(defn- valid-context? [bundle]
  ;; a check that proved nothing shares no context
  (and (if (and (nil? (:context bundle)) (not-any? :args (:laws bundle)))
         true
         (and (map? (:context bundle))
              (every? #(map? (get-in bundle [:context %])) [:defs :tenv :own :sigs])))
       (map? (:contracts bundle))
       (map? (get-in bundle [:contracts :traces]))))

(defn- valid-laws? [bundle]
  (and (vector? (:dependencies bundle))
       (every? map? (:dependencies bundle))
       (vector? (:laws bundle))
       (every? law-entry? (:laws bundle))
       (= (count (:laws bundle)) (count (distinct (map :law (:laws bundle)))))))

(defn- valid-assumptions? [bundle]
  (let [lemmas (get-in bundle [:assumptions :lemmas])
        {:keys [trials max-size seeds] :as tried} (:assumption-trials bundle)]
    (and (map? (:assumptions bundle))
         (map? (get-in bundle [:assumptions :sigs]))
         (vector? lemmas)
         (every? #(and (map? %) (symbol? (:name %)) (some? (:prop %))) lemmas)
         ;; each assumption law that held, with the seed its trials drew
         ;; (none for one evaluated once), to try it again alike
         (map? tried) (pos-int? trials) (pos-int? max-size) (map? seeds)
         (= (set (keys seeds)) (set (map :name lemmas)))
         (every? #(or (nil? %) (int? %)) (vals seeds)))))

(defn- symbol-vec? [v]
  (and (vector? v) (every? symbol? v) (or (empty? v) (apply distinct? v))))

(defn- kernel-reference? [k]
  (and (map? k)
       (string? (:file k)) (seq (:file k))
       (not (re-find #"[/\\]" (:file k)))
       (string? (:sha256 k)) (re-matches #"[0-9a-f]{64}" (:sha256 k))
       (symbol-vec? (:laws k))
       (or (not (contains? k :shell-laws))
           (and (symbol-vec? (:shell-laws k)) (seq (:shell-laws k))))
       (or (seq (:laws k)) (seq (:shell-laws k)))
       (or (not (contains? k :required))
           (let [req (:required k)]
             (and (symbol-vec? req) (seq req) (every? (set (:laws k)) req))))))

(defn- valid-extras? [bundle]
  (and (map? (:sources bundle))
       (every? (fn [[n h]] (and (symbol? n) (string? h) (re-matches #"[0-9a-f]{64}" h)))
               (:sources bundle))
       (map? (:statuses bundle))
       (vector? (:nested bundle))
       (every? map? (:nested bundle))
       (every? (fn [[n st]] (and (symbol? n) (keyword? st))) (:statuses bundle))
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

(defn- bad-kernel-section?
  "Whether evidence ev has an invalid top-level section shape that
  writ.bundle.kernel/verify must refuse as :invalid-kernel-section before
  inspecting :certificates."
  [ev]
  (or (not (map? ev))
      (not (vector? (:laws ev)))
      (and (empty? (:laws ev))
           (or (contains? ev :export) (contains? ev :certificates)))
      (and (seq (:laws ev))
           (not (string? (:export ev))))
      (and (contains? ev :certificates)
           (not (and (vector? (:certificates ev))
                     (every? map? (:certificates ev)))))))

(defn- kernel-checked
  "result with the laws and shell laws evidence ev (read from file f) says
  writ's kernel checked, checked again, and the ones among them writ only
  tested and whose required proof is the kernel's; or the refusal."
  [bundle result ev f]
  ;; a law writ only tested is not one the bundle replays; the reference,
  ;; which the bundle's id covers, names it, and every law and shell law is
  ;; held to the spec's own laws and shell laws
  (let [ref (:kernel bundle)
        replayed (set (map :law (:laws bundle)))
        allowed-laws (set (keys (:statuses bundle)))
        allowed-shell (set (::shell-laws result))
        expected (set (::certificates result))
        stray (when-not (bad-kernel-section? ev)
                (first (remove #(contains? expected (select-keys % [:invariant :property :system :obligations]))
                               (:certificates ev))))
        k (when-not stray ((requiring-resolve 'writ.bundle.kernel/verify) ev allowed-laws allowed-shell))
        checked (set (:kernel-checked k))]
    (cond
      ;; a certificate is of an invariant a check of the spec certifies, of its system, and
      ;; discharges its obligations by the laws that check gives each one
      stray (failure :kernel-certificate-mismatch
                     {:file (str f) :invariant (:invariant stray) :property (:property stray) :system (:system stray)
                      :why "the certificate is not one a check of the spec makes"})

      (not (:ok k)) k

      (not-every? checked (:required ref))
      (failure :kernel-required-unverified
               {:laws (vec (remove checked (:required ref))) :reason :not-checked :file (str f)})

      :else
      (cond-> (assoc result :kernel-checked (:kernel-checked k)
                     :kernel-tested (vec (remove replayed (:kernel-checked k))))
        (:required ref) (assoc :kernel-required (:required ref))
        (:kernel-assumes k) (assoc :kernel-assumes (:kernel-assumes k))
        (:kernel-certificates k) (assoc :kernel-certificates (:kernel-certificates k))
        (:kernel-shell-checked k) (assoc :kernel-shell-checked (:kernel-shell-checked k))
        (:kernel-shell-assumes k) (assoc :kernel-shell-assumes (:kernel-shell-assumes k))))))

(defn- unknown-kernel-laws
  "A refusal when bundle's :kernel reference names a law or shell law the spec
  does not give, else nil."
  [bundle result]
  (let [ref (:kernel bundle)
        bad-laws (vec (remove (set (keys (:statuses bundle))) (:laws ref)))
        bad-shell (vec (remove (set (::shell-laws result)) (:shell-laws ref)))]
    (when (or (seq bad-laws) (seq bad-shell))
      (failure :kernel-unknown-law
               (cond-> {:laws (into bad-laws bad-shell)}
                 (seq bad-shell) (assoc :shell-laws bad-shell))))))

(defn- laws-match-ref? [expected entries]
  (and (vector? entries)
       (= (set expected) (set (map #(when (map? %) (:law %)) entries)))
       (= (count expected) (count entries))))

(defn- evidence-matches-ref? [ref ev]
  (and (map? ev)
       (laws-match-ref? (:laws ref) (:laws ev))
       (if (seq (:shell-laws ref))
         (and (map? (:shell ev))
              (laws-match-ref? (:shell-laws ref) (:laws (:shell ev))))
         (nil? (:shell ev)))))

(defn- verify-kernel
  "result with the laws and shell laws the bundle's kernel evidence file f
  says writ's kernel checked, checked again (writ.bundle.kernel, loaded only
  for a bundle that names one), and :kernel-required the ones whose required
  proof that is; or the refusal. With no file to read, no law is reported
  checked, and :kernel-unverified says why; a bundle with :required laws then
  fails, since their requirement rests on the file."
  [bundle result f]
  (if-let [bad (unknown-kernel-laws bundle result)]
    bad
    (let [ref (:kernel bundle)
          unverified (fn [reason]
                       (if-let [req (:required ref)]
                         (failure :kernel-required-unverified
                                  {:laws req :reason reason :file (some-> f str)})
                         (cond-> (assoc result :kernel-checked []
                                        :kernel-unverified
                                        (cond-> {:laws (:laws ref) :reason reason
                                                 :file (some-> f str)}
                                          (seq (:shell-laws ref)) (assoc :shell-laws (:shell-laws ref))))
                           (seq (:shell-laws ref)) (assoc :kernel-shell-checked []))))]
      (if-not (and f (.isFile (io/file f)))
        (unverified (if f :evidence-missing :no-evidence-file))
        (let [bs (file-bytes f)]
          (if (not= (:sha256 ref) (hash/sha256-bytes bs))
            (failure :kernel-evidence-mismatch
                     {:file (str f) :expected (:sha256 ref) :actual (hash/sha256-bytes bs)})
            (let [ev (edn/read-string (String. bs "UTF-8"))]
              (if-not (evidence-matches-ref? ref ev)
                (failure :kernel-evidence-mismatch
                         {:file (str f) :why "the evidence's laws are not the bundle's"})
                (kernel-checked bundle result ev f)))))))))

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
      (not-empty (spec-prove/total-fns target {:kind (when f :totality) :totality (some? f) :fn f}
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

(def ^:private failing-statuses
  "What a check says of a law it does not pass on: such a check fails."
  #{:failed :vacuous :inconclusive :unproved})

(defn- verify-within
  "verify* of the bundle b of a spec that bundle's spec builds on, as a
  check of it checks that spec: with bundle's spec among those being
  checked, so neither comes back to the other. The refusal, made by
  refuse, when b does not verify; when b names kernel evidence, which no
  check of a spec built on makes; or when the check b is evidence of
  failed a law (its statuses), so what is built on it stands on nothing."
  [bundle b refuse]
  (let [r (if (:kernel b)
            (failure :invalid-bundle {:reason "it names kernel evidence, which a check of a spec built on makes none of"})
            (binding [spec-prove/*using* (conj spec-prove/*using* (:spec bundle))]
              (verify* b)))
        failing (vec (sort-by str (for [[n st] (:statuses b) :when (contains? failing-statuses st)] n)))]
    (cond
      (not (:ok r)) (refuse :rejected r)
      (seq failing) (refuse :failed {:laws failing :statuses (select-keys (:statuses b) failing)})
      :else r)))

(defn- verify-dependencies [bundle]
  (reduce (fn [state dependency]
            (let [result (verify-within
                          bundle dependency
                          (fn [why r]
                            (if (= :rejected why)
                              r
                              (failure :dependency-failed
                                       (assoc r :spec (:spec dependency)
                                              :reason (str "the bundle builds on " (:spec dependency)
                                                           ", whose check fails " (str/join ", " (:laws r))))))))]
              (if-not (:ok result)
                (reduced result)
                (-> state
                    (update :dependency-results conj result)
                    (update :verified merge (qualify-lemmas dependency (:verified result)))))))
          {:ok true :dependency-results [] :verified {}}
          (:dependencies bundle)))

(defn- verify-nested
  "{:ok true :nested [{:spec :target :laws}]}, each nested spec whose
  interface laws of the bundle rely on, with those laws, when the bundle
  carries its bundle, as a check of the spec checks it (statements'
  :nested), that verifies and says its check passed each law; else the
  refusal."
  [bundle st]
  (let [want (into {} (map (juxt :spec identity)) (:nested st))
        have (:nested bundle)
        specs (map :spec have)
        missing (vec (sort-by str (remove (set specs) (keys want))))
        extra (vec (sort-by str (remove #(contains? want %) specs)))]
    (if (or (seq missing) (seq extra) (not= (count specs) (count (distinct specs))))
      (failure :nested-mismatch
               {:missing missing :extra extra
                :reason (str "the bundle's nested bundles are not those of the nested specs its laws rely on"
                             (when (seq missing) (str "; it leaves out " (str/join ", " missing)))
                             (when (seq extra) (str "; it carries " (str/join ", " extra) ", on which no law relies")))})
      (reduce (fn [acc n]
                (let [r (verify-within
                         bundle n
                         (fn [why r]
                           (if (= :rejected why)
                             (failure :nested-rejected
                                      {:spec (:spec n) :error (:error r) :detail (:detail r)
                                       :reason (str "the bundle of nested spec " (:spec n) " does not verify")})
                             (failure :nested-failed
                                      (assoc r :spec (:spec n)
                                             :reason (str "laws of the bundle rely on the interface of nested spec "
                                                          (:spec n) ", whose check fails "
                                                          (str/join ", " (:laws r))))))))]
                  (if (:ok r)
                    (update acc :nested conj {:spec (:spec n) :target (:target n)
                                              :laws (get-in want [(:spec n) :laws])})
                    (reduced r))))
              {:ok true :nested []}
              have))))

(def ^:private default-trials
  "The trials a check gives each law unless told otherwise."
  100)

(def ^:private default-max-size
  "The size a check's trials grow to unless told otherwise."
  50)

(defn- assumption-failure
  "nil when each assumption the bundle says held holds when checked again
  as the check checks it (statements' :assumption-results): a signature
  of a fn that resolves outside the target, a law that does not call the
  target and passes its trials, run with the seed the check drew, at
  least as many and as large as a check's defaults; else the refusal."
  [bundle st]
  (let [tried (-> (:assumption-trials bundle)
                  ;; never fewer trials, or smaller values, than a check's
                  ;; defaults: a bundle may not shrink the test it is held to
                  (update :trials max default-trials)
                  (update :max-size max default-max-size))
        rs ((:assumption-results st) (:assumptions bundle) tried)
        seeds (get-in bundle [:assumption-trials :seeds])]
    (if-let [bad (first (remove #(= :held (:status %)) rs))]
      (let [n (or (:assumption bad) (:fn bad))]
        (failure :assumption-failed
                 (cond-> {:assumption n
                          :reason (str "the bundle says assumption " n " held, but checked again it does not"
                                       (when (:why bad) (str ": " (:why bad))))}
                   (:counterexample bad) (assoc :counterexample (:counterexample bad)))))
      {:ok true
       :results (mapv #(if-let [a (:assumption %)] (assoc % :seed (get seeds a)) %) rs)})))

(defn- trusted
  "Each assumption the bundle's proofs may rest on, checked again but not
  proved: a signature (:fn, :evidence :resolved) or a law (:assumption,
  its :evidence what its trials came to, run again), with the laws of
  the bundle whose proofs rest on it."
  [bundle results]
  (let [resting (fn [used]
                  (vec (sort-by str (for [e (:laws bundle)
                                          :when (some #{used} (:assumptions-used e))]
                                      (:law e)))))]
    (vec (for [r results]
           (if-let [a (:assumption r)]
             (cond-> {:assumption a :evidence (:evidence r)
                      :laws (resting (str "assume." (:spec bundle) "/" a))}
               (:seed r) (assoc :seed (:seed r)))
             {:fn (:fn r) :evidence :resolved
              :laws (resting (str "assume." (:fn r)))})))))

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

;; Sources. A bundle names every namespace verify loads that is not
;; writ's own, by the sha256 of its text: the spec, its target and proof
;; namespace, the specs it uses and the nested specs its laws rely on,
;; their targets, and the project namespaces each requires. They are held
;; to the classpath before any is loaded.

(def ^:private writ-root
  "Where writ's own sources are: a namespace found there is the verifier's."
  (let [u (str (io/resource "writ/bundle.clj"))]
    (subs u 0 (- (count u) (count "writ/bundle.clj")))))

(defn- source-resource
  "The source of namespace ns on the classpath, or nil."
  [ns]
  (let [base (-> (name ns) (str/replace "-" "_") (str/replace "." "/"))]
    (or (io/resource (str base ".clj")) (io/resource (str base ".cljc")))))

(defn- libspec-names
  "The namespaces a :require or :use libspec names, prefix lists read out."
  [spec]
  (cond (symbol? spec) [spec]
        (and (sequential? spec) (symbol? (first spec)))
        (let [[h & more] spec]
          (if (or (empty? more) (keyword? (first more)))
            [h]
            (mapcat (fn [s] (map #(symbol (str h "." %)) (libspec-names s))) more)))
        :else []))

(defn- ns-requires
  "The namespaces source text's ns form requires or uses."
  [text]
  (let [form (try (binding [*read-eval* false] (read-string {:read-cond :allow} text))
                  (catch Throwable _ nil))]
    (when (and (seq? form) (= 'ns (first form)))
      (distinct (for [clause (rest form)
                      :when (and (seq? clause) (contains? #{:require :use} (first clause)))
                      spec (rest clause)
                      n (libspec-names spec)]
                  n)))))

(defn loaded-sources
  "{ns sha256} of each namespace among roots, and those their ns forms
  require, transitively, that has its source on the classpath and is not
  writ's, clojure's or jolt's."
  [roots]
  (loop [todo (vec roots), seen #{}, out (sorted-map)]
    (if (empty? todo)
      out
      (let [n (first todo), todo (subvec todo 1)
            url (when-not (contains? seen n) (source-resource n))]
        (if (or (nil? url)
                (re-find #"^(clojure|jolt)\." (str n))
                (str/starts-with? (str url) writ-root))
          (recur todo (conj seen n) out)
          (let [text (slurp url)]
            (recur (into todo (ns-requires text)) (conj seen n) (assoc out n (hash/sha256 text)))))))))

(defn- verify-sources
  "nil when each source the bundle names is on the classpath with the
  sha256 the bundle gives it; else the refusal, naming the first that is
  missing or changed."
  [bundle]
  (first (for [[n h] (sort-by (comp str key) (:sources bundle))
               :let [url (source-resource n)
                     actual (some-> url slurp hash/sha256)]
               :when (not= h actual)]
           (if url
             (failure :source-changed {:ns n :expected h :actual actual
                                       :reason (str "the source of " n " is not the one the bundle was made from")})
             (failure :source-missing {:ns n :reason (str "the source of " n " is not on the classpath")})))))

(defn- sources-complete
  "nil when the bundle names every source the loaded spec's check loads
  (statements' :roots); else the refusal."
  [bundle statements]
  (let [want (loaded-sources (:roots statements))
        have (:sources bundle)
        missing (vec (sort-by str (remove #(contains? have %) (keys want))))
        extra (vec (sort-by str (remove #(contains? want %) (keys have))))]
    (when (or (seq missing) (seq extra))
      (failure :sources-mismatch
               {:missing missing :extra extra
                :reason (str "the bundle's sources are not the ones its spec's check loads"
                             (when (seq missing) (str "; it leaves out " (str/join ", " missing)))
                             (when (seq extra) (str "; it names " (str/join ", " extra) ", which the check does not load")))}))))

;; Laws. verify loads the spec and makes every law a check of it runs,
;; with writ.spec.check's own code (law-statements), then holds the
;; bundle to them: each law the check ran is in :statuses and no other;
;; each law the bundle proves is one of them, said to be proved, stating
;; what the spec gives; each law said to be proved is proved here.

(defn- statements
  "The laws a check of the bundle's spec runs (writ.spec.check/law-statements),
  the spec loaded with the target and proof namespace the bundle names."
  [bundle]
  ((requiring-resolve 'writ.spec.check/law-statements)
   (:spec bundle)
   (cond-> {:target (:target bundle) :proof (:proof bundle)}
     (contains? bundle :depth) (assoc :depth (:depth bundle)))))

(defn- stated-props
  "{name {:proof p :alias a}}: each law of statements st as a proof entry
  states it (writ.spec.prove/prover-prop) and as an alias does (erased,
  its calls not sent to an arity)."
  [bundle st]
  (let [{:keys [refs target]} st
        spec-ns (:spec bundle)
        arities (arity/call-arities target (keys (get-in bundle [:context :defs])))]
    (into {} (for [{:keys [name qp]} (:laws st)]
               [name (when qp
                       {:proof (spec-prove/prover-prop qp refs spec-ns target arities)
                        :alias (spec-prove/erase-law qp refs spec-ns)})]))))

(defn- refuse-law [law why]
  (failure :law-mismatch {:law law :reason why}))

(defn- name-mismatch
  "A law the bundle names that the spec does not give, or one the spec
  gives that the bundle's statuses leave out."
  [bundle st stated]
  (or (first (for [n (sort-by str (concat (map :law (:laws bundle)) (keys (:statuses bundle))))
                   :when (not (contains? stated n))]
               (refuse-law n (str "law " n " is not a law the spec gives"))))
      (first (for [{n :name} (:laws st)
                   :when (not (contains? (:statuses bundle) n))]
               (refuse-law n (str "law " n ", which the spec gives, is not in the bundle's statuses"))))))

(defn- status-mismatch
  "A proof of a law the bundle does not say is proved, a law it says is
  proved with no proof, or runtime evidence of a law the check ran and
  proved or did not run."
  [bundle entries]
  (let [statuses (:statuses bundle)]
    (or (first (for [e (:laws bundle)
                     :when (not= :proved (get statuses (:law e)))]
                 (refuse-law (:law e) (str "the bundle proves law " (:law e) " but says it is "
                                           (some-> (get statuses (:law e)) name)))))
        (first (for [[n status] (sort-by (comp str key) statuses)
                     :when (and (= :proved status) (not (contains? entries n)))]
                 (refuse-law n (str "the bundle says law " n " is proved but holds no proof of it"))))
        (first (for [{n :law} (:runtime-evidence bundle)
                     :when (contains? #{nil :proved} (get statuses n))]
                 (refuse-law n (str "the bundle lists runtime evidence of law " n " the check did not find")))))))

(defn- states-its-law?
  "Does entry e state what stated gives its law? An alias may differ in
  the names of its bound variables."
  [stated e]
  (if (= :alias (:kind e))
    (let [p (get-in stated [(:law e) :alias])]
      (and (some? p) (proposition/alpha= (:prop e) p)))
    (= (get-in e [:args :prop]) (get-in stated [(:law e) :proof]))))

(defn- termination-mismatch
  "A termination law of a fn some law of the bundle takes at its
  totality, which stands on it, not proved here."
  [bundle st entries]
  (let [taken (set (mapcat #(keys (get-in % [:args :total-fns])) (:laws bundle)))]
    (first (for [[n f] (sort-by (comp str key) (:deferred st))
                 :when (and (contains? taken (symbol (str (:target st)) (str f)))
                            (not (contains? entries n)))]
             (refuse-law n (str "law " n ", a termination law the target's source gives, is not proved in"
                                " the bundle, which takes " f " at its totality"))))))

(defn- law-mismatch
  "The first way the bundle's laws are not the laws its spec's check
  runs, as a refusal naming the law, or nil."
  [bundle st]
  (let [stated (stated-props bundle st)
        entries (into {} (map (juxt :law identity)) (:laws bundle))]
    (or (name-mismatch bundle st stated)
        (status-mismatch bundle entries)
        (first (for [e (:laws bundle)
                     :when (not (states-its-law? stated e))]
                 (refuse-law (:law e) (str "law " (:law e) " does not state what the spec gives"))))
        (termination-mismatch bundle st entries)
        (first (for [e (:laws bundle)
                     :when (and (= :loop (:kind e))
                                (not= (:loop e) (get (:loops st) (get-in e [:loop :spec :fn]))))]
                 (refuse-law (:law e) (str "law " (:law e) "'s loop is not the loop the target's source has")))))))

(defn- total-unproved?
  "Is entry e a proof of law l, which may not throw, as the law with
  that dropped? The check proves a step law so when it cannot prove the
  step never throws, and says so; only a law that is not a fn's totality
  may be."
  [l e]
  (and (:total l) (not (evidence/totality? l)) (not (get-in e [:args :total]))))

(defn- args-mismatch
  "nil when each proof of the bundle replays with the arguments a check
  of its spec gives the prover for its law, made from the loaded code
  (writ.spec.prove/replay-args): the definitions, signatures, types and
  flags; else the refusal, naming the law and what differs."
  [bundle st]
  (let [by-name (into {} (map (juxt :name identity)) (:laws st))
        entries (filter :args (:laws bundle))
        rs (for [e entries
                 :let [l (get by-name (:law e))]]
             (cond-> (assoc (select-keys l [:kind :lemma :termination :totality :total :fn])
                            :law (:law e) :prop (:qp l))
               (total-unproved? l e) (dissoc :total)))
        expected (spec-prove/replay-args (:prover-in st) (:assumptions bundle) rs)
        context (update (:context bundle) :tenv dissoc :writ.spec/refines)]
    (first (for [e entries
                 :let [actual (select-keys (merge context (:args e)) spec-prove/replayed-arg-keys)
                       want (get expected (:law e))
                       ks (filter #(not= (get actual %) (get want %)) spec-prove/replayed-arg-keys)]
                 :when (seq ks)]
             (failure :law-mismatch
                      {:law (:law e) :keys (vec ks)
                       :reason (str "law " (:law e) " replays with " (str/join ", " (map name ks))
                                    " other than a check of its spec gives the prover")})))))

(defn- assumption-mismatch
  "nil when each assumption the bundle carries is one the spec makes,
  as the spec states it; else the refusal."
  [bundle st]
  (let [{:keys [sigs lemmas]} (:assumptions bundle)]
    (or (first (for [[q sig] (sort-by (comp str key) sigs)
                     :when (not= sig (get (:assumes st) q ::none))]
                 (failure :assumption-mismatch
                          {:assumption q :reason (str "the bundle assumes " q " where the spec does not, or not so")})))
        (first (for [{:keys [name prop]} lemmas
                     :when (not= prop (get (:assumptions st) name ::none))]
                 (failure :assumption-mismatch
                          {:assumption name :reason (str "the bundle assumes " name " where the spec does not, or not so")}))))))

(defn- dependency-mismatch
  "nil when each dependency the bundle replays is of a spec its spec
  uses; else the refusal."
  [bundle st]
  (first (for [d (:dependencies bundle)
               :when (not (contains? (set (get-in st [:e :uses])) (:spec d)))]
           (failure :dependency-mismatch
                    {:spec (:spec d) :reason (str "the bundle replays " (:spec d) ", which its spec does not use")}))))

(defn- verify-statements
  "The laws a check of the bundle's spec, loaded, runs, when the bundle
  is what that check makes: its sources, assumptions, dependencies and
  laws; else the refusal."
  [bundle]
  (let [st (statements bundle)]
    (if-not (:ok st)
      st
      (or (sources-complete bundle st)
          (assumption-mismatch bundle st)
          ;; before any proof is held to the assumptions it replays with
          (let [a (assumption-failure bundle st)]
            (if-not (:ok a)
              a
              (or (dependency-mismatch bundle st)
                  (law-mismatch bundle st)
                  (args-mismatch bundle st)
                  (assoc st :assumed (:results a)))))))))

(defn- noting-total-unproved
  "Result r's laws, each proved with its :total dropped noted so: that
  it never throws is not proved."
  [r bundle st]
  (let [by-name (into {} (map (juxt :name identity)) (:laws st))
        dropped (set (for [e (:laws bundle)
                           :when (and (:args e) (total-unproved? (get by-name (:law e)) e))]
                       (:law e)))]
    (update r :laws (fn [ls] (mapv #(cond-> % (contains? dropped (:law %)) (assoc :total-unproved true)) ls)))))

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
    ;; the sources first: nothing is loaded that is not the source the
    ;; bundle was made from
    (let [st (or (verify-sources bundle) (verify-statements bundle))
          nested (when (:ok st) (verify-nested bundle st))
          dependencies (when (:ok nested) (verify-dependencies bundle))
          contracts (when (:ok dependencies) (verify-contracts bundle))]
      (cond
        (not (:ok st)) st
        (not (:ok nested)) nested
        (not (:ok dependencies)) dependencies
        (not (:ok contracts)) contracts
        :else
        (let [r (verify-laws bundle dependencies (assumed-lemmas bundle) contracts
                             (replay-context bundle))]
          (cond-> r
            (:ok r) (-> (noting-total-unproved bundle st)
                        (assoc :sources (vec (keys (:sources bundle)))
                               ::certificates (:certificates st)
                               ::shell-laws (:shell-laws st)
                               :statuses (:statuses bundle)
                               :nested (:nested nested)
                               :trusted (trusted bundle (:assumed st))))))))))

(defn verify
  "Replay the bundle at a path, or a bundle value, and check its kernel
  evidence again when it names some. {:ok true :laws […] :trusted […]
  :nested […] …, :trusted each assumption the proofs may rest on, checked
  again, with the laws resting on it, :nested each nested spec verified
  with the bundle, and
  :kernel-checked […] for a bundle with kernel evidence, :kernel-tested
  the ones among them writ only tested, which the bundle does not replay,
  :kernel-required those whose required proof is the kernel's,
  :kernel-assumes {law text} those checked under an assumption,
  :kernel-shell-checked […] the shell laws checked again, and
  :kernel-shell-assumes {law text} those checked under an assumption}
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
       (dissoc result :verified :rules :dependency-results :context ::certificates ::shell-laws))
     (catch Throwable e
       (failure :verification-error {:message (ex-message e)})))))
