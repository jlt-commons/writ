(ns writ.source
  "One source reader, variadic policy, and source registry for writ.

  Consolidates:
  - reading top-level forms from a path, File, URL, or Reader (`try-read-forms`,
    `read-forms`) with `*read-eval*` false and `:read-cond :allow`, returning
    `{::unreadable detail}` instead of silently truncating when a file does not
    read in full;
  - writ's unified arity & variadic policy (`parse-params`, `param-arity`,
    `defn-arities`, `valid-defn?`): single-arity defns may be fixed or variadic
    with one rest parameter after `&`; multi-arity defns (`writ.arity`) and
    multimethods (`writ.multi`) take fixed arities only;
  - #59's reading of defrecords, closed multimethods, and multi-arity defns
    (`expand-forms`, `index-forms`, `read-ns-defns`, `var-defn`);
  - the explicit source registry (`registry`, `register!`, `registered-source`)
    used by `defmodel` and the kernel cache."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.arity :as arity]
            [writ.multi :as multi]
            [writ.record :as record]))

;; ── Source location ─────────────────────────────────────────────────────────────────────

(defn source-url
  "The classpath URL of namespace `ns-sym`'s source file (.clj or .cljc), or nil."
  [ns-sym]
  (let [base (-> (name ns-sym) (str/replace "-" "_") (str/replace "." "/"))]
    (some io/resource [(str base ".clj") (str base ".cljc")])))

(defn var-file
  "The source (classpath URL or existing File) named by var `v`'s :file metadata,
   or nil when `v` has none (e.g. a REPL-defined var with nil or \"NO_SOURCE_PATH\")."
  [v]
  (let [file (:file (meta v))]
    (when (and (string? file) (seq file) (not= "NO_SOURCE_PATH" file))
      (or (io/resource file)
          (let [f (io/file file)] (when (.isFile f) f))))))

;; ── Reading top-level forms ─────────────────────────────────────────────────────────────

(defn unreadable?
  "True when `x` is an unreadable-source result returned by `try-read-forms` or
   `read-ns-defns`."
  [x]
  (boolean (and (map? x) (contains? x ::unreadable))))

(defn- unreadable-detail [source ex]
  (let [line (:clojure.error/line (ex-data ex))]
    (str "could not read " source
         (when line (str " at line " line))
         ": " (ex-message ex))))

(defn- ns-after-first [forms form the-ns load-ns?]
  (or (when (and (empty? forms) (seq? form) (= 'ns (first form)) (symbol? (second form)))
        (or (find-ns (second form))
            (when load-ns?
              (try (require (second form)) (find-ns (second form))
                   (catch Throwable _ nil)))))
      the-ns))

(defn try-read-forms
  "Read every top-level form from `source` (a path, File, URL, or Reader) with
   `*read-eval*` false and `:read-cond :allow`. After an initial `(ns ...)` form
   (or in `:ns` when given), subsequent forms are read in that namespace so `::k`
   and `::alias/k` resolve as when compiled. Each list form carries its :line.

   Returns a vector of forms on success, or `{::unreadable detail}` (with the
   original exception in `::cause` metadata) if any form fails to read — never
   silently truncating."
  ([source] (try-read-forms source nil))
  ([source {:keys [ns load-ns?] :or {load-ns? true}}]
   (let [init-ns (cond (symbol? ns) (the-ns ns)
                       ns ns
                       :else *ns*)
         eof (Object.)
         err (Object.)
         failure (volatile! nil)]
     (with-open [r (clojure.lang.LineNumberingPushbackReader. (io/reader source))]
       (loop [forms [], the-ns init-ns]
         (let [form (try (binding [*ns* the-ns *read-eval* false]
                           (read {:eof eof :read-cond :allow} r))
                         (catch Exception ex
                           (vreset! failure
                                    (with-meta {::unreadable (unreadable-detail source ex)}
                                      {::cause ex}))
                           err))]
           (cond (identical? form eof) forms
                 (identical? form err) @failure
                 :else (recur (conj forms form)
                              (if ns the-ns (ns-after-first forms form the-ns load-ns?))))))))))

(defn read-forms
  "Read every top-level form from `source` (a path, File, URL, or Reader). Throws
   if any form cannot be read (never silently truncates)."
  ([source] (read-forms source nil))
  ([source opts]
   (let [r (try-read-forms source opts)]
     (if (unreadable? r)
       (throw (or (::cause (meta r))
                  (ex-info (::unreadable r) {::unreadable (::unreadable r)})))
       r))))

;; ── Unified arity & variadic policy ─────────────────────────────────────────────────────

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(defn variadic?
  "True when parameter vector `params` carries a `&` rest parameter."
  [params]
  (boolean (and (vector? params) (some #{'&} params))))

(defn parse-params
  "Validate and classify parameter vector `params` under writ's variadic policy:
   - Fixed: `[a b]` -> `{:fixed [a b] :rest nil :rest? false :min 2 :max 2}`
   - Variadic: `[a & more]` -> `&` must appear once and be followed by exactly one
     rest parameter (not `&`; a symbol when `:simple-rest?` is true) ->
     `{:fixed [a] :rest more :rest? true :min 1 :max nil}`
   Throws `:writ/error` on malformed `&` unless `:strict?` is false (returns nil)."
  ([params] (parse-params params nil))
  ([params {:keys [strict? simple-rest? name] :or {strict? true}}]
   (when (vector? params)
     (let [[fixed [amp rest-p & extra]] (split-with #(not= '& %) params)
           bad? (and amp (or (nil? rest-p)
                             (= '& rest-p)
                             (seq extra)
                             (and simple-rest? (not (symbol? rest-p)))))]
       (cond
         (and bad? strict?)
         (fail! (when name (str "`" name "`: "))
                "a rest parameter must be followed by exactly one rest name")
         bad? nil
         amp {:fixed (vec fixed) :rest rest-p :rest? true :min (count fixed) :max nil}
         :else {:fixed (vec fixed) :rest nil :rest? false
                :min (count fixed) :max (count fixed)})))))

(defn param-arity
  "{:min :max} for parameter vector `params` (nil :max means variadic)."
  [params]
  (when-let [p (parse-params params {:strict? false})]
    (select-keys p [:min :max])))

(defn defn-form?
  "True when `f` is a top-level `(defn name ...)` or `(defn- name ...)` form."
  [f]
  (and (seq? f)
       (contains? '#{defn defn- clojure.core/defn clojure.core/defn-} (first f))
       (symbol? (second f))))

(defn- parse-multi-arity [nm a]
  (when-not (vector? (first a))
    (fail! "`" nm "` has an arity that does not start with a parameter vector: " (pr-str a)))
  (assoc (parse-params (first a) {:name nm})
         :params (first a) :body (rest a)))

(defn- multi-arities
  "Parse the arities of a multi-arity defn `nm` from `tail` when variadic
   clauses are allowed (e.g. `clojure.set/union`). Validates every parameter
   vector via `parse-params`, permits at most one variadic arity, and refuses
   duplicate fixed arity counts or non-map trailing forms."
  [nm tail]
  (let [[arities trail] (split-with seq? tail)]
    (when (or (next trail) (and (seq trail) (not (map? (first trail)))))
      (fail! "`" nm "` has a form after its arities that is not an attribute map"))
    (let [parsed (mapv #(parse-multi-arity nm %) arities)
          fixed-counts (map :min (remove :rest? parsed))]
      (when (> (count (filter :rest? parsed)) 1)
        (fail! "`" nm "` has more than one variadic arity"))
      (when-let [d (first (for [[n c] (frequencies fixed-counts) :when (> c 1)] n))]
        (fail! "`" nm "` has two arities of " d " parameter(s)"))
      parsed)))

(defn defn-arities
  "Parse a `defn`/`defn-` form under writ's unified arity & variadic policy:
   - Single-arity (fixed or well-formed variadic): one arity map
   - Multi-arity: fixed arities only via `writ.arity/arities-of` by default
     (a variadic arity inside a multi-arity defn is refused); pass
     `{:allow-multi-variadic? true}` to also allow a well-formed variadic clause
     alongside fixed arities (as in `clojure.set/union`).
   Returns a vector of `{:params :body :fixed :rest :rest? :min :max}`, or nil
   when `f` is not a defn form. Throws `:writ/error` on policy violation."
  ([f] (defn-arities f nil))
  ([f {:keys [allow-multi-variadic?]}]
   (when (defn-form? f)
     (let [[h nm & tail] f
           tail (if (string? (first tail)) (rest tail) tail)
           tail (if (map? (first tail)) (rest tail) tail)]
       (cond
         (vector? (first tail))
         (let [ps (first tail)]
           [(assoc (parse-params ps {:name nm}) :params ps :body (rest tail))])

         (seq? (first tail))
         (if allow-multi-variadic?
           (multi-arities nm tail)
           (let [norm (if (namespace h) (cons (symbol (name h)) (rest f)) f)]
             (mapv (fn [[ps body]]
                     (assoc (parse-params ps {:name nm}) :params ps :body body))
                   (arity/arities-of norm))))

         :else
         (fail! "`" nm "` requires a parameter vector or arities"))))))

(defn valid-defn?
  "True when `f` is a `defn`/`defn-` conforming to writ's arity and variadic policy.
   Accepts the same optional `opts` map as `defn-arities`."
  ([f] (valid-defn? f nil))
  ([f opts]
   (boolean (and (defn-form? f)
                 (try (boolean (defn-arities f opts))
                      (catch clojure.lang.ExceptionInfo _ false))))))

(defn expand-forms
  "Apply writ's #59 reading (`writ.record`, `writ.multi`, `writ.arity`) to top-level
   `forms`: defrecords become their constructors, closed multimethods become one defn,
   and multi-arity defns split into per-arity defns."
  ([forms] (arity/split-forms (multi/expand-forms (record/expand-forms forms))))
  ([forms ns] (arity/split-forms (multi/expand-forms (record/expand-forms forms)) ns)))

;; ── Registered sources (defmodel) ───────────────────────────────────────────────────────

(defonce ^{:doc "\"ns/name\" -> {:form (fn name ...) :ns ns-sym}: explicitly registered sources,
  with the fn the var held as :value when it is known."}
  registry (atom {}))

(defn register!
  "Record the source of `ns-sym/fname`: `fn-form` read in `ns-sym`. `value`, when given, is the
   fn it defines, and the source stands only while the var holds it."
  ([ns-sym fname fn-form]
   (swap! registry assoc (str ns-sym "/" fname) {:form fn-form :ns ns-sym}))
  ([ns-sym fname fn-form value]
   (swap! registry assoc (str ns-sym "/" fname) {:form fn-form :ns ns-sym :value value})))

(defn registered
  "Snapshot of all explicitly registered sources (\"ns/name\" -> {:form :ns})."
  []
  (update-vals @registry #(dissoc % :value)))

(defn registered-source
  "The explicitly registered source {:form :ns} for var `v`, or nil when it has none or was
   given another value since."
  [v]
  (when-let [entry (get @registry (str (ns-name (:ns (meta v))) "/" (:name (meta v))))]
    (when (or (not (contains? entry :value)) (identical? (:value entry) @v))
      (dissoc entry :value))))

;; ── Indexed namespace sources & cache ───────────────────────────────────────────────────

(defonce ^{:doc "ns-sym -> {name form, ::methods ..., ::records ..., ::refines ...} or {::unreadable detail}."}
  ns-cache (atom {}))

(defn- record-entries [f]
  (when-let [{rname :name fields :fields} (try (record/record-parts f) (catch Exception _ nil))]
    (let [[ctor from-map] (record/constructor-names rname)]
      {ctor {:record rname :fields fields :kind :ctor}
       from-map {:record rname :fields fields :kind :map}})))

(defn refine-pred-name
  "The name of the predicate fn, `Name?`, that `f` defines when it reads as writ.spec's
   `(refine Name …)` under any alias; else nil. Whether its head is writ.spec's is for the
   caller, who has the namespace."
  [f]
  (when (and (seq? f) (symbol? (first f)) (= "refine" (name (first f))) (simple-symbol? (second f)))
    (symbol (str (second f) "?"))))

(defn- head-in? [f hs]
  (and (seq? f) (contains? hs (first f)) (symbol? (second f))))

(defn definition-lines
  "{name #{line ...}} of top-level forms `fs`: the lines a var each of them names has when
   its last definition here is the one loaded, that definition's line and the line of any
   `declare` after it, which resets the var's. Empty for forms read without lines."
  [fs]
  (reduce (fn [acc f]
            (let [line (:line (meta f))
                  defines (fn [ns] (reduce #(assoc %1 %2 #{line}) acc ns))]
              (cond
                (or (nil? line) (not (seq? f))) acc
                (head-in? f '#{def defn defn- defmulti clojure.core/defn clojure.core/defn-}) (defines [(second f)])
                (head-in? f '#{defrecord}) (defines (record/constructor-names (second f)))
                (refine-pred-name f) (defines [(refine-pred-name f)])
                (= 'declare (first f)) (reduce #(update %1 %2 (fnil conj #{}) line) acc (filter symbol? (rest f)))
                :else acc)))
          {} fs))

(defn misplaced
  "Why var `v` is not what the top-level definition of its name says, given `lines`
   (`definition-lines`), or nil: `v` was defined at another line, by a form inside another
   one, after an `in-ns`, or by a file changed since it was loaded, so the definition read is
   not the one that runs."
  [v lines]
  (let [{nm :name line :line} (meta v)
        at (get lines nm)]
    (when (and at (not (contains? at line)))
      (str v " was defined at line " (or line "?") ", and the last top-level definition of `" nm
           "` in its file is at line " (first (sort at))
           ": load the file again if it changed, or define it once, at the top level"))))

(defn index-forms
  "Index top-level forms `fs` for source lookup:
   - closed multimethods expanded via `writ.multi/expand-forms` (falling back to `fs`
     when a namespace contains a multimethod writ does not expand)
   - defns validated via `valid-defn?` with `{:allow-multi-variadic? true}` so
     multi-arity defns with a variadic clause (e.g. `clojure.set/union`) remain
     available for fixed-arity resolution while malformed `&` forms are dropped
   - defs kept as-is
   - `::methods`: `{name #{dispatch-value}}` of the namespace's defmethods
   - `::records`: `{ctor-name {:record R :fields [...] :kind :ctor|:map}}` of its defrecords
   - `::refines`: `{Name? form}` of its `(refine Name …)` forms (`refine-pred-name`)
   - `::lines`: `definition-lines` of the forms.
   Of two definitions of one name the later is kept, as when the file loads."
  [fs]
  (let [expanded (try (multi/expand-forms fs) (catch Exception _ fs))
        methods (reduce (fn [acc f]
                          (if (head-in? f '#{defmethod})
                            (update acc (second f) (fnil conj #{}) (nth f 2))
                            acc))
                        {} fs)
        ;; {name [kind entry]}, each form's definitions replacing earlier ones of the name
        defs (reduce (fn [acc f]
                       (cond
                         (or (valid-defn? f {:allow-multi-variadic? true}) (head-in? f '#{def}))
                         (assoc acc (second f) [::form f])
                         (head-in? f '#{defrecord})
                         (into acc (update-vals (record-entries f) #(vector ::records %)))
                         (refine-pred-name f) (assoc acc (refine-pred-name f) [::refines f])
                         :else acc))
                     {} expanded)
        of-kind (fn [k] (into {} (keep (fn [[nm [k' x]]] (when (= k k') [nm x]))) defs))]
    (assoc (of-kind ::form)
           ::methods methods ::records (of-kind ::records) ::refines (of-kind ::refines)
           ::lines (definition-lines fs))))

(defn read-file-defns
  "Read and index `source` in namespace `ns-sym`, returning the indexed map or
   `{::unreadable detail}` if the file does not read in full."
  [ns-sym source]
  (let [fs (try-read-forms source {:ns ns-sym})]
    (if (unreadable? fs) fs (index-forms fs))))

(defn read-ns-defns
  "Cached indexed defns/defs/records/methods of namespace `ns-sym`'s source file,
   or `{::unreadable detail}` when the file does not read in full."
  [ns-sym]
  (or (get @ns-cache ns-sym)
      (let [defns (if-let [url (source-url ns-sym)]
                    (read-file-defns ns-sym url)
                    {})]
        (swap! ns-cache assoc ns-sym defns)
        defns)))

(defn- fn-ns
  "The munged name of the namespace fn `f`'s class says it was made in, or nil when the class
   names none."
  [f]
  (second (re-matches #"(?:class )?([^$]+)\$.*" (str (class f)))))

(defn closed-multimethod?
  "True unless `v` holds a MultiFn whose runtime dispatch values differ from those
   defined in its source (`defns`'s `::methods`), or one of whose methods another
   namespace put in place of the source's."
  [v defns]
  (or (not (instance? clojure.lang.MultiFn @v))
      (let [ms (methods @v)
            home (munge (str (ns-name (:ns (meta v)))))]
        (and (= (set (keys ms)) (get-in defns [::methods (:name (meta v))]))
             (every? #(contains? #{nil home} (fn-ns %)) (vals ms))))))

(defn lookup-defn
  "Look up var `v` in indexed namespace forms `defns` (as returned by `index-forms`,
   `read-file-defns`, or `read-ns-defns`):
   - returns `defns` unchanged when it is `{::unreadable detail}`
   - returns `{::unreadable detail}` when the file's definition is not the one `v` was
     loaded from (`misplaced`)
   - returns `{:form defn-form :ns nsym}` (with `:file` when non-nil) for a defn or
     closed multimethod
   - returns `{:record {:record R :fields [...] :kind :ctor|:map} :ns nsym}` (with
     `:file` when non-nil) for an unshadowed defrecord constructor
   - returns `{:refine form :ns nsym}` (with `:file` when non-nil) for the predicate `Name?`
     of a `(refine Name …)` form
   - returns nil otherwise (including when a `def` shadows a record constructor or an
     open multimethod has runtime methods beyond its source)."
  ([v defns] (lookup-defn v defns (ns-name (:ns (meta v))) nil))
  ([v defns nsym file]
   (if (unreadable? defns)
     defns
     (let [nm (:name (meta v))
           base (cond-> {:ns nsym} file (assoc :file file))]
       (when-let [found (if-let [form (get defns nm)]
                          (when (and (defn-form? form) (closed-multimethod? v defns))
                            (assoc base :form form))
                          (let [rec (get-in defns [::records nm])
                                refine (get-in defns [::refines nm])]
                            (cond rec (assoc base :record rec)
                                  refine (assoc base :refine refine))))]
         (if-let [why (misplaced v (::lines defns))]
           {::unreadable why}
           found))))))

(defn- source-key
  "Canonical identity for a source `s` (File or URL) so a File and a file: URL
   pointing to the same path compare equal."
  [s]
  (try
    (cond
      (instance? java.io.File s) (.getCanonicalPath ^java.io.File s)
      (and (instance? java.net.URL s) (= "file" (.getProtocol ^java.net.URL s)))
      (.getCanonicalPath (io/file s))
      :else (str s))
    (catch Exception _ (str s))))

(defn var-defn
  "Look up var `v`'s source definition from its file via the unified reader:
   - returns nil when `v` has no resolvable :file metadata (e.g. defined or redefined
     at the REPL) or is not found
   - returns `{::unreadable detail}` when the file does not read in full, or its definition
     is not the one `v` was loaded from (`misplaced`)
   - returns `{:form defn-form :ns ns-sym :file file}` for a defn or closed multimethod
   - returns `{:record {:record R :fields [...] :kind :ctor|:map} :ns ns-sym :file file}`
     for a defrecord constructor
   - returns `{:refine form :ns ns-sym :file file}` for a `(refine Name …)`'s `Name?`.
   With `{:classpath-only? true}`, requires `v`'s :file to match its namespace's
   classpath `source-url` and always reads through `read-ns-defns` (so every modelled
   namespace is tracked in `ns-cache` / `read-namespaces`), returning nil otherwise."
  ([v] (var-defn v nil))
  ([v {:keys [classpath-only?]}]
   (when-let [f (var-file v)]
     (let [nsym (ns-name (:ns (meta v)))
           url (source-url nsym)
           same-url? (and url (= (source-key url) (source-key f)))]
       (when (or same-url? (not classpath-only?))
         (let [defns (if same-url?
                       (read-ns-defns nsym)
                       (read-file-defns nsym f))]
           (lookup-defn v defns nsym (:file (meta v)))))))))

(defn forget-sources!
  "Drop cached namespace source indexes (the next read reads files afresh)."
  []
  (reset! ns-cache {}))

(defn read-namespaces
  "The namespaces whose source files were read since the last `forget-sources!`, sorted."
  []
  (vec (sort (keys @ns-cache))))
