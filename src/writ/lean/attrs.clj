(ns writ.lean.attrs
  "Lean's declaration attributes the meta layer and instance synthesis read, as environment
  extensions (Lean's EnvironmentExtension).  The kernel export carries types and values only, so
  the attributes come from a separate corpus, one JSON row per attribute, from the toolchain that
  produced the export (resources/writ/lean/init-attrs.ndjson.gz for the Init writ ships):
    class             -> :classes             (Lean classExtension; name strings)
    reducibility      -> :reducibility-status (name string -> Lean ReducibilityStatus string)
    default-instance  -> :default-instances   (class string -> [[instance prio] ...], latest first)
    unification-hint  -> :unification-hints   (meta/add-unification-hint-entry)
    simp              -> :simp-lemmas, :simp-priorities, :simp-origins, :simp-erased,
                         :simp-erased-registered, :simp-masked (Lean's addSimpTheorem replayed in
                         corpus order, add-simp-entry), with :simp-order {name -> corpus position}
    unfold            -> :simp-unfold         (name strings; @[simp] definitions to unfold)
    unfold-thms       -> :simp-unfold-thms    (name string -> [equation theorem strings])
    recursive         -> :recursive-defs      (writ.lean.meta.rec-ext)
    smart-unfolding   -> :smart-unfolding-defs
  and Lean's @[instance] table (resources/writ/lean/init-instances.tsv.gz) -> :instances.
  Rows of other kinds (extern, csimp, impl) are read and ignored here.  Only rows whose names are
  constants of the env are kept, so a corpus dumped from a larger Init serves a smaller one.
  Named simp sets (Lean's register_simp_attr) live in :simp-sets (add-to-simp-set).

  Ported from Ansatz's src/ansatz/attrs.clj (import-attr-tuples) and the metadata part of
  src/ansatz/core.clj (prepare-proof-session) (Apache 2.0).  See NOTICE."
  (:require [clojure.data.json :as json]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.lean.env :as env]
            [writ.lean.init-supplement :as supplement]
            [writ.lean.matchers :as matchers]
            [writ.lean.meta :as meta]
            [writ.lean.name :as name]
            [writ.lean.tc :as tc]
            [writ.lean.tactic.instance :as inst]
            [writ.lean.tactic.simp.simp-theorems :as simp-theorems]
            [writ.lean.tactic.simp.simproc :as simproc]))

(def ^:private kind->ext
  {"class" :classes
   "reducibility" :reducibility-status
   "default-instance" :default-instances
   "unification-hint" :unification-hints
   "simp" :simp-lemmas
   "unfold" :simp-unfold
   "unfold-thms" :simp-unfold-thms
   "recursive" :recursive-defs
   "smart-unfolding" :smart-unfolding-defs})

(def default-simp-priority
  "Lean's `eval_prio default`: the priority of a @[simp] lemma that names none."
  1000)

(def ^:private reducibility-statuses
  #{"reducible" "semireducible" "irreducible" "instanceReducible" "implicitReducible"})

(def ^:private max-priority 4294967295)

(defn- row->tuple
  "A JSON attribute row -> [kind name target prio], or nil for a kind not read here.  A simp row
  whose origin is not Lean's default (post, forward) carries a fifth element {:post :inv}
  (Lean's `Origin.decl n post inv`); an unfold-thms row's target is its equation theorems.  A
  row of a kind read here that is malformed fails."
  [line]
  (let [{:strs [kind name target prio status post inv theorems] :as row} (json/read-str line)
        valid-name? #(and (string? %) (not (str/blank? %)))]
    (when (contains? kind->ext kind)
      (when-not (and (valid-name? name)
                     (case kind
                       "reducibility" (contains? reducibility-statuses status)
                       "default-instance" (and (valid-name? target) (integer? prio) (<= 0 prio max-priority))
                       "simp" (and (or (nil? prio) (and (integer? prio) (<= 0 prio max-priority)))
                                   (or (nil? post) (boolean? post)) (or (nil? inv) (boolean? inv)))
                       "unfold-thms" (and (vector? theorems) (every? valid-name? theorems))
                       true))
        (throw (ex-info "invalid attribute row" {:row row})))
      (let [tuple [kind name (case kind "reducibility" status "unfold-thms" theorems target) prio]]
        (if (and (= "simp" kind) (or (true? inv) (false? post)))
          (conj tuple {:post (boolean (if (nil? post) true post)) :inv (boolean inv)})
          tuple)))))

(defn parse-attr-lines
  "JSON attribute lines -> tuples [kind name target prio] of the kinds read here."
  [lines]
  (into [] (comp (remove str/blank?) (keep row->tuple)) lines))

;; --- @[simp]: Lean's SimpTheorems replayed --------------------------------------------------

(defn simp-registered?
  "Lean `lemmaNames.contains (.decl n _ inv)` for the inherited @[simp] state: a visible entry
  of that name and direction, or an erased origin registered again (:simp-erased-registered)."
  [e n inv]
  (or (and (not inv) (contains? (env/get-extension e :simp-lemmas #{}) n))
      (boolean (some #(= inv (:inv %)) (get (env/get-extension e :simp-origins {}) n)))
      (contains? (env/get-extension e :simp-erased-registered #{}) [n inv])))

(defn- erase-simp-origin
  "Lean eraseCore (SimpTheorems.lean:612-622) for the inherited origin key [n inv]: [n inv] is
  erased and unregistered; its entries move to :simp-masked {name -> #{entry}}, kept so that an
  explicit `simp [n]` (uneraseSimpEntry) can restore them in their phases."
  [e n inv]
  (let [prio (get (env/get-extension e :simp-priorities {}) n default-simp-priority)
        fwd? (and (not inv) (contains? (env/get-extension e :simp-lemmas #{}) n))
        moving (cond-> (into #{} (filter #(= inv (:inv %))) (get (env/get-extension e :simp-origins {}) n))
                 fwd? (conj {:post true :inv false :prio prio}))
        e (-> e
              (env/update-extension :simp-erased #{} conj [n inv])
              (env/update-extension :simp-erased-registered #{} disj [n inv])
              (env/update-extension :simp-origins {}
                                    (fn [m] (let [left (into #{} (remove #(= inv (:inv %))) (get m n))]
                                              (if (seq left) (assoc m n left) (dissoc m n))))))]
    (cond-> e
      fwd? (-> (env/update-extension :simp-lemmas #{} disj n)
               (env/update-extension :simp-priorities {} dissoc n))
      (seq moving) (env/update-extension :simp-masked {} update n (fnil into #{}) moving))))

(defn- with-entry
  "Lean DiscrTree.insertKeyValue replaces the value equal to the new one (same proof at the same
  keys): a re-registration in the same phase and direction replaces the earlier priority."
  [entries entry]
  (conj (into #{} (remove #(and (= (:post %) (:post entry)) (= (:inv %) (:inv entry)))) entries)
        entry))

(defn- add-simp-entry
  "Lean SimpTheorems.addSimpTheorem (SimpTheorems.lean:643-652) replayed for one inherited
  @[simp] tuple, in corpus (module) order:
  - first erase the registered converse, in EITHER direction (eraseFwdIfBwd, :634-638);
  - then register the origin; an erased origin stays erased (addSimpTheorem never un-erases,
    only `simp [n]` does, :702-705), so its entry goes to :simp-masked;
  - a visible default origin (post, forward) is a :simp-lemmas name with its priority in
    :simp-priorities when not the default; any other visible origin is an entry in
    :simp-origins {name -> #{{:post :inv :prio}}} with its own priority.
  :simp-order records the first registration position of each name, Lean's insertion order."
  [e n prio origin]
  (let [post (boolean (:post origin true)) inv (boolean (:inv origin false))
        prio (or prio default-simp-priority)
        entry {:post post :inv inv :prio prio}
        e (env/update-extension e :simp-order {}
                                (fn [m] (if (contains? m n) m (assoc m n (count m)))))
        e (if (simp-registered? e n (not inv)) (erase-simp-origin e n (not inv)) e)]
    (cond
      (contains? (env/get-extension e :simp-erased #{}) [n inv])
      (-> e
          (env/update-extension :simp-erased-registered #{} conj [n inv])
          (env/update-extension :simp-masked {} update n with-entry entry))
      (and post (not inv))
      (cond-> (env/update-extension e :simp-lemmas #{} conj n)
        ;; Lean's simp priority is load-bearing: `Bool.false_eq`/`Bool.true_eq` are
        ;; `@[simp low]` and rewrite each other's output
        (not= prio default-simp-priority) (env/update-extension :simp-priorities {} assoc n prio)
        (= prio default-simp-priority) (env/update-extension :simp-priorities {} dissoc n))
      :else
      (env/update-extension e :simp-origins {} update n with-entry entry))))

(defn simp-lemma-names
  "The visible forward post @[simp] names of `env`, in corpus (registration) order."
  [env]
  (let [order (env/get-extension env :simp-order {})]
    (sort-by #(get order % Long/MAX_VALUE) (env/get-extension env :simp-lemmas #{}))))

(defn simp-origin-entries
  "The inherited non-default @[simp] origins (`@[simp ↓]`, `@[simp ←]`) as origin descriptors
  {:name :post :inv :priority} for writ.lean.tactic.simp/make-simp-lemmas (Lean keeps them in
  SimpTheorems.pre / as inverse SimpTheorems, SimpTheorems.lean:453-473, 643-652)."
  [env]
  (let [order (env/get-extension env :simp-order {})]
    (for [[n origins] (sort-by #(get order (key %) Long/MAX_VALUE) (env/get-extension env :simp-origins {}))
          {:keys [post inv prio]} (sort-by (juxt :post :inv) origins)]
      {:name n :post post :inv inv :priority prio})))

(defn import-attr-tuples
  "[env' stats]: `env` with the attribute tuples loaded into their extensions, keeping only names
  `present?` says are constants (default: env/lookup).  `stats` counts the rows loaded per
  extension (non-default simp origins count as :simp-origins), plus :skipped."
  [env tuples {:keys [present?]}]
  (let [present? (or present? (fn [n] (some? (env/lookup env (name/from-string n)))))]
    (reduce (fn [[e stats] [k n target prio origin]]
              (if-let [ext (kind->ext k)]
                (if (present? n)
                  [(case k
                     "unification-hint" (meta/add-unification-hint-entry e n)
                     ;; Meta/Instances.lean addDefaultInstanceEntry: cons onto the class's list
                     "default-instance" (env/update-extension e ext {} update target #(into [[n (long prio)]] %))
                     "reducibility" (env/update-extension e ext {} assoc n target)
                     "simp" (add-simp-entry e n prio origin)
                     ;; SimpTheorems.lean registerDeclToUnfoldThms: owner -> equations
                     "unfold-thms" (env/update-extension e ext {} assoc n (vec target))
                     (env/update-extension e ext #{} conj n))
                   (update stats (if origin :simp-origins ext) (fnil inc 0))]
                  [e (update stats :skipped (fnil inc 0))])
                [e stats]))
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
  is a class whether or not the corpus has its row), and the @[simp] lemmas of Lean's Init that
  the subset leaves out (writ.lean.init-supplement), registered after the corpus's."
  [env]
  (let [[env supplemented] (supplement/add-lemmas env)
        present? (fn [n] (some? (env/lookup env (name/from-string n))))
        [env _] (import-attr-tuples env (bundled-attrs) {:present? present?})
        env (reduce (fn [e n] (if (simp-registered? e n false) e (add-simp-entry e n nil nil)))
                    env supplemented)
        env (matchers/install env (into {} (filter (fn [[n _]] (present? n))) (matchers/bundled-matchers)))
        index (inst/load-bundled-instances {:present? present?})]
    (-> env
        (env/with-extension :instances index)
        (env/with-extension :classes (into (env/get-extension env :classes #{})
                                           (map name/->string) (keys index))))))

;; --- named simp sets (Lean's `register_simp_attr`) -------------------------------------------
;; Lean Meta/Tactic/Simp/RegisterCommand.lean `register_simp_attr s` makes a simp extension `s`;
;; `attribute [s] d` adds a declaration to it, and Elab/Tactic/Simp.lean resolveSimpIdTheorem?
;; reads an identifier that names no constant as a set: `simp [s]` uses its members.  A set is the
;; :simp-sets extension {set-name -> [member ...]}: a theorem is a rewrite rule, a definition is
;; unfolded (its equation lemmas, as `simp [d]`).  It branches with the env.

(defn- simp-set-member
  "A member as stored: a name string (Lean's default origin) or, for `attribute [s ↓]` /
  `[s ←]`, an origin {:name n :post p :inv i} (Lean SimpEntry.thm with Origin.decl n post inv)."
  [entry]
  (if (map? entry)
    (let [post (boolean (:post entry true)) inv (boolean (:inv entry false))
          n (str (:name entry))]
      (if (and post (not inv)) n {:name n :post post :inv inv}))
    (str entry)))

(defn- prop-decl?
  "Lean `isProp info.type` (Meta/Tactic/Simp/Attr.lean:53)."
  [env n]
  (when-let [ci (env/lookup env (name/from-string n))]
    (meta/prop? (tc/mk-tc-state env) (:type ci))))

(defn add-to-simp-set
  "`env` with the declarations `names` registered in the simp set `set-name` (Lean
  `attribute [set-name] names…`), in order.  An entry is a name (string or symbol) or an origin
  {:name n :post bool :inv bool}.  The members are the set's registration log; simp-set-entries
  gives its state.  `←` on a definition is rejected as Lean's attribute does (Attr.lean:18-21);
  an inverse member is preprocessed when it is registered (SimpTheorems.lean:726-729), so an
  irreversible `←` entry never enters the replay."
  [env set-name names]
  (let [[env members]
        (reduce (fn [[env members] entry]
                  (let [m (simp-set-member entry)
                        n (when (map? m) (:name m))
                        ;; Lean addDeclToUnfold runs getEqnsFor? at registration
                        env ((requiring-resolve 'writ.lean.elab.eqns/realize-eqns) env (if (map? m) (:name m) m))]
                    (when (:inv m)
                      (when-not (env/lookup env (name/from-string n))
                        (throw (ex-info (str "Unknown constant: " n) {:kind :elab-error :name n})))
                      (when-not (prop-decl? env n)
                        (throw (ex-info (str "Invalid `←` modifier: `" n "` is a declaration name to be unfolded")
                                        {:kind :elab-error :name n})))
                      ((requiring-resolve 'writ.lean.tactic.simp/make-simp-lemmas) env [{:name n :inv true}]))
                    [env (if (= m (peek members)) members (conj members m))]))
                [env (get (env/get-extension env :simp-sets {}) (str set-name) [])] names)]
    (env/update-extension env :simp-sets {} assoc (str set-name) members)))

(defn- ignore-equations?
  "Lean Simp.ignoreEquations (SimpTheorems.lean:535-536): a projection function or a reducible
  definition."
  [env n]
  (or (some? (meta/projection-fn-info env n)) (meta/reducible-const? env n)))

(defn- expand-set-member
  "What `attribute [s ↓ ←] n` registers (Meta/Tactic/Simp/Attr.lean:43-56): a simproc goes to
  the set's simproc extension; a proposition is one theorem at the default priority; a
  definition goes through addDeclToUnfold."
  [env {:keys [name post] :as entry}]
  (cond
    (simproc/is-builtin-simproc name) {:simprocs [{:name name :post post}]}
    (or (prop-decl? env name) (nil? (env/lookup env (writ.lean.name/from-string name))))
    {:theorems [(assoc entry :prio default-simp-priority)]}
    :else (simp-theorems/attr-entries-of-decl env name post default-simp-priority
                                              #(ignore-equations? env %))))

(defn simp-set-entries
  "The simp set `set-name`'s replayed state {:entries [{:name :post :inv :prio}] :erased
  :to-unfold :simprocs} (Lean's SimpTheorems and simprocs of that extension), or nil when no
  such set exists."
  [env set-name]
  (env/memo env ::simp-set-entries (str set-name)
            #(when-let [members (get (env/get-extension env :simp-sets {}) (str set-name))]
               (simp-theorems/replay-set members (fn [m] (expand-set-member env m))))))

(defn simp-set
  "The names of the simp set `set-name`'s members in `env` (strings, registration order, without
  duplicates; a member erased by a later converse registration is left out), or nil when no such
  set exists."
  [env set-name]
  (when-let [members (get (env/get-extension env :simp-sets {}) (str set-name))]
    (let [{:keys [erased]} (simp-set-entries env set-name)]
      (->> members
           (map simp-theorems/set-member->entry)
           (remove #(contains? erased [(:name %) (:inv %)]))
           (map :name) distinct vec))))
