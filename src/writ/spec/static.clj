(ns writ.spec.static
  "The target's source: reading it, giving its defns the spec's
  signatures, writ's static check over it, and `scan`."
  (:require [writ.spec.env-graph :as env]
            [clojure.string :as str]
            [writ.arity :as arity]
            [writ.multi :as multi]
            [writ.record :as record]
            [writ.book :as book]
            [writ.brand :as brand]
            [writ.check :as ck]
            [writ.kind :as kind]
            [writ.loop :as loop]
            [writ.source :as source]
            [writ.spec.returns :as returns]
            [writ.spec.vars :as vars]
            [writ.types :as ty]
            [writ.spec.surface :refer [defn-parts fail! members source-url state-param subst-var]]
            [writ.spec.prop :refer [head?]]))

;; --- the target's source -----------------------------------------------------

(def ^:private spec-forms-accepted
  (str "is not supported: in the code a spec covers, writ checks def, defn and declare "
       "forms, defrecords of fields and closed multimethods (the ns form and comment "
       "blocks are skipped)"))

(defn- annotate-defn
  "Put a spec signature on a plain defn: param types as :writ/type, the
  return type as the name's :tag -- where writ's checker reads them."
  ([f sig] (annotate-defn f sig nil nil))
  ([f sig decreases] (annotate-defn f sig decreases nil))
  ([f sig decreases requires]
  (let [{:keys [head name doc attrs params body]} (defn-parts f)]
    (when-not (vector? params)
      (fail! "`" name "` is multi-arity; `ann` gives a single signature"))
    (let [fixed (vec (take-while #(not= '& %) params))
          rest? (some #{'&} params)]
      (when (if rest?
              (< (count (:params sig)) (count fixed))
              (not= (count (:params sig)) (count fixed)))
        (fail! "`ann " name "` gives " (count (:params sig)) " parameter type(s) but `"
               name "` takes " (count fixed)))
      (let [types (:params sig)
            params* (loop [ps params, ts types, out []]
                      (cond
                        (empty? ps) out
                        (= '& (first ps)) (into out ps)
                        (or (symbol? (first ps)) (coll? (first ps)))
                        (recur (rest ps) (rest ts)
                               (conj out (vary-meta (first ps) assoc :writ/type (first ts))))
                        :else (recur (rest ps) (rest ts) (conj out (first ps)))))]
        (let [attrs (cond-> attrs
                      decreases (assoc :writ/decreases decreases)
                      requires (assoc :writ/requires requires))]
          (apply list (concat [head (vary-meta name assoc :tag (:ret sig))]
                              (when doc [doc]) (when attrs [attrs])
                              [params*] body))))))))

(declare erase erase-data refines-of)

(declare ns-names core-name?)

(defn- validate-loop-specs! [target loop-specs forms]
  (doseq [{:keys [fn bindings]} loop-specs]
    (let [f (first (filter #(and (ck/defn-form? %) (= fn (second %))) forms))]
      (when-not f
        (fail! "`loop-spec " fn "` names no defn in " target))
      (when-let [why (loop/shape-problem f (count bindings))]
        (fail! "`loop-spec " fn "` " why))))
  nil)

(defn- validate-decreases-via! [e]
  (let [via (get-in e [:writ.spec/proof :decreases-via])]
    (doseq [[f _] via]
      (when-not (contains? (:anns e) f)
        (fail! "`decreases-via " f "` names no signed fn"))
      (let [ls (first (filter #(= f (:fn %)) (:loop-specs e)))]
        (when-not (or (get-in e [:contracts f :decreases]) (get-in ls [:opts :decreases]))
          (fail! "`decreases-via " f "` needs an `ann " f "` :decreases measure"
                 (when ls (str ", or a :decreases in `loop-spec " f "`")))))))
  nil)

(defn- target-forms
  "The target's top-level forms, as read: from the source text e carries
  (:writ.spec/source, a bundle's), else from the target's source file."
  [{:keys [target] :as e}]
  (if-let [text (:writ.spec/source e)]
    (binding [*ns* (the-ns 'user)]
      (source/read-forms (java.io.StringReader. text)))
    (source/read-forms (source-url target))))

(defn record-ctors
  "The constructors of the spec's records."
  [e]
  (set (mapcat record/constructor-names (keys (:records e)))))

(defn- validate-records!
  "Each record of the spec names a defrecord of target, with its fields
  in its order."
  [target recs forms]
  (when (seq recs)
    (let [defs (record/records forms)]
      (doseq [[r fields] recs
              :let [real (get defs r)]]
        (when-not real
          (fail! "`record-type " r "` names no defrecord of " target))
        (when (not= (vec fields) (vec real))
          (fail! "`record-type " r "` gives fields " (pr-str (vec fields)) ", but the defrecord's are "
                 (pr-str (vec real))))))))

(defn- static-forms
  "The target's top-level forms, a multi-arity defn read as a defn per
  arity, and each defn a mutant stands in for read as the mutant's
  source."
  [{:keys [target] :as e}]
  (cond->> (source/expand-forms (target-forms e) target)
    ;; steps that run at once: the code is checked as the calls it runs,
    ;; its futures, pmap and core.async read away (returns/unscheduled)
    (some #(and (seq? %) (contains? '#{all any} (first %))) (mapcat (comp vals second) (:behaviour-graph e)))
    (mapv #(returns/unscheduled target %))
    ;; declared state vars: the code is checked over the values they hold
    (seq (:behaviour-vars e))
    (mapv #(vars/purified (set (map first (:behaviour-vars e))) %))
    ;; a mutant's source in place of the fn's own
    (:writ.spec/forms-override e)
    (mapv #(if (and (ck/defn-form? %) (contains? (:writ.spec/forms-override e) (second %)))
             (get (:writ.spec/forms-override e) (second %))
             %))))

(defn- defn-privacy
  "{name private?} for each defn among forms."
  [forms]
  (into {} (keep (fn [f] (when (ck/defn-form? f)
                           (let [p (defn-parts f)]
                             [(:name p) (or (= "defn-" (name (first f)))
                                            (boolean (:private (meta (:name p)))))]))))
        forms))

(defn- static-loop-spec-fns
  "A loop-spec's fn, and a fn whose tail loop terminates by a measure read
  off its guard, certified with no spec."
  [{:keys [target] :as e} anns others]
  (into (set (map :fn (:loop-specs e)))
        (for [f others
              :when (and (ck/defn-form? f)
                         (contains? anns (second f))
                         (not-any? #(= (second f) (:fn %)) (:loop-specs e))
                         (binding [loop/*target* target]
                           (loop/terminates? f (get anns (second f)))))]
          (second f))))

(defn- static-extra-sigs
  "The signatures the spec assumes, by the qualified name an alias
  resolves to, and by a name the target refers."
  [e nsf refs]
  (let [sig-of #(erase (get (:assumes e) %) refs)
        {:keys [refers] :as names} (some-> (first nsf) ns-names)]
    (merge (into {} (for [q (keys (:assumes e))] [q (sig-of q)]))
           ;; a core fn by its plain name, where the
           ;; code reads that name as core's
           (into {} (for [q (keys (:assumes e))
                          :when (and (= "clojure.core" (namespace q))
                                     (core-name? names (symbol (name q))))]
                      [(symbol (name q)) (sig-of q)]))
           (into {} (for [[r q] refers :when (contains? (:assumes e) q)]
                      [r (sig-of q)])))))

(defn- static-loop-results
  "After the book is checked: each decreases-via fn must have its
  obligation, and the loop-specs are completed and proved.  The result
  of a static check that passes."
  [{:keys [target] :as e} defns anns others]
  (let [via (get-in e [:writ.spec/proof :decreases-via])
        form-of (fn [f] (first (filter #(and (seq? %) (= f (second %))) others)))
        specs (binding [loop/*target* target]
                (mapv (fn [spec]
                        (let [form (form-of (:fn spec))
                              spec (loop/complete spec anns (:contracts e) form)]
                          ;; a measure outside the linear fragment, or one
                          ;; decreases-via hints, is proved as a law
                          (cond-> spec
                            (or (contains? via (:fn spec))
                                (not (loop/linear-measure? spec anns (:contracts e) form)))
                            (assoc :deferred-termination true))))
                      (:loop-specs e)))
        loop-laws (binding [loop/*target* target]
                    (vec (mapcat #(loop/termination-laws % anns (:contracts e) (form-of (:fn %)))
                                 (filter :deferred-termination specs))))
        obligations (into @ck/*decreases-obligations* loop-laws)
        _ (doseq [[f _] via]
            (when-not (some #(and (= f (:fn %)) (#{:decreases :loop-decreases} (:kind %))) obligations)
              (fail! "`decreases-via " f "` names a fn with no self-call or function-tail `recur`")))
        proofs (binding [loop/*target* target]
                 (loop/check-specs specs anns (:contracts e) others))
        evidence (into {}
                       (for [spec specs
                             :let [f (first (filter #(and (seq? %) (= (:fn spec) (second %))) others))]]
                         [(:fn spec) {:target target :form f :spec spec :sig (get anns (:fn spec))}]))]
    {:ok true :defns defns :loop-proofs proofs :loop-evidence evidence
     :decreases-obligations obligations}))

(defn- annotate-signed
  "forms, each defn the spec signs annotated with its type and contract."
  [e anns forms]
  (mapv (fn [f]
          (if (and (ck/defn-form? f) (contains? anns (second f)))
            (annotate-defn f (get anns (second f))
                           (get-in e [:contracts (second f) :decreases])
                           (get-in e [:contracts (second f) :requires]))
            f))
        forms))

(defn- case-states
  "fn name -> {state parameter index -> the constructors its anns let in},
  for each fn whose anns all step from constructor states."
  [e refs]
  (let [decl (into (set (keys refs)) (map second (:data e)))]
    (into {} (for [[f cls] (:clauses e)
                   :let [idx (distinct (map #(state-param decl (:params (:sig %))) cls))]
                   :when (= 1 (count idx))
                   :let [i (first idx)
                         ms (mapcat #(members (nth (:params (:sig %)) i nil)) cls)]
                   :when (and (seq ms) (every? #(:ctor (get refs %)) ms))]
               [f {i (set ms)}]))))

(defn- fn-anns
  "e's anns of fns: a wait step's ann types the values it holds, and it
  has no fn to check."
  [e]
  (into {} (remove #(env/wait-step? e (key %))) (:anns e)))

(defn static-check
  "Run writ's rules over the target's source with the spec's types, each
  refinement read as its base type.  Returns {:ok true :defns {name
  private?}} or {:ok false :error msg}."
  [{:keys [target data] :as e}]
  (try
    (let [anns (fn-anns e), forms (static-forms e)
          defns (defn-privacy forms)
          missing (remove #(contains? defns %) (sort (keys anns)))
          refs (refines-of e)
          ;; a brand is checked before the types are erased to their bases
          _ (let [brands (set (keep #(when (:brand %) (:name %)) (vals refs)))
                  ;; any other refinement is its base, down to a brand
                  to-brands (fn to-brands [t]
                              (cond
                                (and (symbol? t) (contains? refs t) (not (contains? brands t)))
                                (to-brands (:base (get refs t)))
                                (seq? t) (apply list (map to-brands t))
                                (vector? t) (mapv to-brands t)
                                (map? t) (into {} (map (fn [[k v]] [k (to-brands v)])) t)
                                :else t))]
              (brand/check! (filter ck/defn-form? forms)
                            (into {} (for [[k sig] anns] [k (to-brands (dissoc sig :clauses))]))
                            brands
                            (map to-brands data)))
          ;; preserve Any!, Float!, Double! so static checking catches NaN-bearing arithmetic
          anns (into {} (map (fn [[k sig]] [k (erase sig refs)])) anns)
          own-names (set (map second data))
          data (mapv #(erase-data % refs)
                     (concat data (remove #(contains? own-names (second %)) (:writ.spec/uses-data e))))]
      (when (seq missing)
        (fail! "the spec gives `" (first missing) "` a signature, but `" target
               "` defines no fn `" (first missing) "`"))
      (validate-decreases-via! e)
      (validate-records! target (:records e) (target-forms e))
      (validate-loop-specs! target (:loop-specs e) forms)
      (let [forms* (annotate-signed e anns forms)
            [nsf others] [(filter #(head? % "ns") forms*) (remove #(head? % "ns") forms*)]]
        (binding [ck/*affine* false
                  ck/*descend-all* true
                  ck/*loop-spec-fns* (static-loop-spec-fns e anns others)
                  ck/*loop-bound* (let [defns (delay (returns/forms-defns target forms))]
                                    (fn [nm] (returns/loop-bound target nm @defns)))
                  ck/*decreases-via* (set (keys (get-in e [:writ.spec/proof :decreases-via])))
                  ck/*decreases-obligations* (atom [])
                  ty/*tagged* true
                  ty/*case-states* (case-states e refs)
                  book/*forms-accepted* spec-forms-accepted
                  book/*extra-sigs* (static-extra-sigs e nsf refs)]
          (book/check-book (vec (concat nsf data others)))
          (static-loop-results e defns anns others))))
    (catch Throwable ex
      {:ok false :error (-> (or (ex-message ex) (str ex))
                            arity/display
                            (multi/explain (try (multi/multi-names (book/read-forms (source-url target)))
                                                (catch Throwable _ #{}))))})))

(defn- form-name [f]
  (when (and (seq? f) (symbol? (second f))) (second f)))

(defn- scan-form-status
  "[status why] of form f, named nm: checked against the ns forms nsf and
  the forms kept above it, or blocked by a name it uses that did not pass."
  [nsf kept blocked nm f]
  (let [dep (first (keep #(when (symbol? %)
                            (let [s (symbol (name %))]
                              (when (and (not= nm s) (contains? blocked s)) s)))
                         (tree-seq coll? seq (rest f))))]
    (if dep
      [(get blocked dep)
       (str "it uses `" dep "`, which "
            (if (= :needs-ann (get blocked dep))
              "needs an `ann` first"
              "writ cannot check"))]
      (try
        (binding [ck/*affine* false
                  ck/*descend-all* true
                  ty/*tagged* true
                  book/*forms-accepted* spec-forms-accepted]
          (book/check-book (vec (concat nsf kept [f]))))
        [:ok nil]
        (catch Throwable e
          (let [m (arity/display (str/replace (or (ex-message e) (str e)) #"^Writ: " ""))]
            [(if (str/includes? m "must be a finite collection") :needs-ann :no)
             m]))))))

(defn- scan-rows
  "A row per form of body, each checked in order against the ns forms nsf
  and the forms above it that passed."
  [nsf body]
  (loop [fs body, kept [], blocked {}, out []]
    (if-let [f (first fs)]
      (let [nm (form-name f)
            [status why] (scan-form-status nsf kept blocked nm f)]
        (recur (rest fs)
               (if (= :ok status) (conj kept f) kept)
               (if (and nm (not= :ok status)) (assoc blocked nm status) blocked)
               (conj out (cond-> {:name nm :head (first f) :status status
                                  :private? (boolean (or (head? f "defn-")
                                                         (and nm (:private (meta nm)))))}
                           why (assoc :why why)))))
      out)))

(defn- scan-label
  "A scanned form's name, with its head when it is no def or defn, and
  whether it is private."
  [{:keys [name head private?]}]
  (str (or name head)
       (when-not (contains? #{"defn" "defn-" "def"} (clojure.core/name head))
         (str " (" head ")"))
       (when private? " (private)")))

(defn- scan-message
  "The summary of a scan of target's rows, to read."
  [target rows]
  (let [group (fn [k title]
                (when-let [rs (seq (filter #(= k (:status %)) rows))]
                  (str "\n\n" title
                       (apply str (for [r rs]
                                    (str "\n  " (scan-label r)
                                         (when (:why r) (str ": " (:why r)))))))))
        n (fn [k] (count (filter #(= k (:status %)) rows)))]
    (str "writ.spec/scan " target ": " (n :ok) " of " (count rows)
         " forms can be checked"
         (when (pos? (n :needs-ann)) (str ", " (n :needs-ann) " more once signed"))
         (group :ok "can be checked:")
         (group :needs-ann "can be checked once an `ann` types its collection:")
         (group :no "cannot be checked:"))))

(defn scan
  "Which of `target`'s top-level forms writ could check, before any spec is
  written.  Reads the source from the classpath without loading it, and
  checks each form in order against the forms above it that passed.
  Returns {:target t :forms [{:name :head :private? :status :why}]}, with
  :status :ok, :needs-ann (it fails only because a collection it recurses
  over has no type, which an `ann` gives it) or :no, and :message, a
  summary to read."
  [target]
  (let [forms (book/read-forms (source-url target))
        nsf (filterv #(head? % "ns") forms)
        body (remove #(or (head? % "ns") (head? % "comment")) forms)
        rows (scan-rows nsf body)]
    {:target target
     :forms rows
     :message (scan-message target rows)}))

;; --- the call graph --------------------------------------------------------------

(defn ns-names
  "The names an ns form brings in: {:aliases {alias lib} :refers {name
  lib/name} :excludes #{name}}, from its :require clauses and the
  clojure.core names its :refer-clojure :exclude leaves out."
  [ns-form]
  (assoc
  (reduce (fn [acc [lib & opts]]
            (let [o (apply hash-map (take (* 2 (quot (count opts) 2)) opts))]
              (cond-> acc
                (symbol? (:as o)) (assoc-in [:aliases (:as o)] lib)
                (sequential? (:refer o))
                (update :refers into (map (fn [r] [r (symbol (name lib) (name r))]))
                        (:refer o)))))
          {:aliases {} :refers {}}
          (for [clause (rest ns-form)
                :when (and (seq? clause) (= :require (first clause)))
                spec (rest clause)
                :when (or (vector? spec) (symbol? spec))]
            (if (symbol? spec) [spec] (seq spec))))
  :excludes (set (for [clause (rest ns-form)
                       :when (and (seq? clause) (= :refer-clojure (first clause)))
                       :let [o (apply hash-map (take (* 2 (quot (count (rest clause)) 2)) (rest clause)))]
                       x (:exclude o)]
                   x))))

(defn core-name?
  "Does a namespace with these names read the plain name nm as
  clojure.core's?"
  [{:keys [refers excludes]} nm]
  (not (or (contains? refers nm) (contains? excludes nm))))

(defn refines-of
  "name -> refinement for the spec's own refinements, and those of the
  specs it builds on, its own first."
  [e]
  (let [m (into {} (map (juxt :name identity)) (concat (:writ.spec/uses-refines e) (:refines e)))
        ;; an alias of a refinement, (refine High HighBand), says what
        ;; HighBand says: its test is that one's, of its own value
        said (fn said [r seen]
               (let [b (:base r), br (when (symbol? b) (get m b))]
                 (if (and (true? (:pred r)) br (not (contains? seen b)) (not (:brand r)))
                   (let [br (said br (conj seen b))]
                     (if (true? (:pred br))
                       r
                       (assoc r :pred (subst-var (:pred br) (:var br) (:var r))
                                :pred-form (subst-var (or (:pred-form br) (:pred br)) (:var br) (:var r)))))
                   r)))]
    (into {} (for [[k r] m] [k (said r #{k})]))))

(def ^:private numeric-base-types
  '#{Nat Int Float Double Float! Double!})

(defn- flatten-or [xs]
  (mapcat #(if (and (seq? %) (= 'Or (first %))) (flatten-or (rest %)) [%]) xs))

(defn- numeric-base? [t]
  (and (symbol? t) (contains? numeric-base-types (symbol (name t)))))

(defn erase
  "A type (or a signature, or a data form) with each refinement replaced
  by its base type."
  [t refines]
  (cond
    (and (symbol? t) (contains? refines (symbol (name t))))
    (erase (:base (get refines (symbol (name t)))) refines)
    ;; one of several types: their base when they share one, else unknown
    (and (seq? t) (= 'Or (first t)))
    (let [bs (distinct (flatten-or (map #(erase % refines) (rest t))))
          bases (distinct (map #(if (kind/literal-type? %) (kind/literal-base %) %) bs))]
      (cond (= 1 (count bs)) (first bs)
            ;; a choice of literals stays one, so a value outside it is caught
            (and (seq bs) (every? kind/literal-type? bs)) (apply list 'Or bs)
            (= 1 (count bases)) (first bases)
            (and (seq bases) (every? numeric-base? bases)) (apply list 'Or bs)
            (some kind/nan-type? bs) 'Any!
            :else 'Any))
    (seq? t) (apply list (map #(erase % refines) t))
    (vector? t) (mapv #(erase % refines) t)
    (map? t) (into {} (map (fn [[k v]] [k (erase v refines)])) t)
    :else t))

(defn erase-keeping-choices
  "As erase, but a choice of types stays the choice of their erasures, so a
  binder the prover ranges over is one of the types it names, and not Any:
  a binder of the refinements' bases ranges over every value writ draws, and
  no fewer."
  [t refines]
  (let [er #(erase-keeping-choices % refines)]
    (cond
      (and (symbol? t) (contains? refines (symbol (name t))))
      (er (:base (get refines (symbol (name t)))))
      (and (seq? t) (= 'Or (first t)))
      (let [bs (distinct (map er (rest t)))]
        (if (= 1 (count bs)) (first bs) (apply list 'Or bs)))
      (seq? t) (apply list (map er t))
      (vector? t) (mapv er t)
      (map? t) (into {} (map (fn [[k v]] [k (er v)])) t)
      :else t)))

(defn erase-data
  "A data form with refinements in its field types erased; the type's and
  constructors' own names are left as they are."
  [f refs]
  (let [[h nm & more] f
        [params ctors] (if (vector? (first more)) [(first more) (rest more)] [nil more])]
    (apply list (concat [h nm] (when params [params])
                        (for [c ctors]
                          (if (seq? c) (apply list (first c) (map #(erase % refs) (rest c))) c))))))
