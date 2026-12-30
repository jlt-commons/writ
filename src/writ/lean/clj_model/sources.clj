(ns writ.lean.clj-model.sources
  "The source a law's callees are modelled from: a namespace's top-level defns read from its
   file (`find-source`), a def of constant data (`find-constant`), and a component's fns
   guarded by their :requires (`requires-override`). Moved from writ.lean.clj-model.laws; a
   refusal carries that namespace's ::reason, as before."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.kind :as kind]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.translate :as tr]
            [writ.multi :as multi]
            [writ.record :as record]))

(defn- unsupported! [kind msg]
  (throw (ex-info msg {:writ.lean.clj-model.laws/reason kind})))

(def ^:private ns-forms
  "ns-sym → {name defn-form}: the top-level defns of a namespace's source file."
  (atom {}))

(defn- source-file [ns-sym]
  (let [base (-> (str ns-sym) (str/replace "-" "_") (str/replace "." "/"))]
    (some io/resource [(str base ".clj") (str base ".cljc")])))

(defn- record-defns
  "The constructors of `(defrecord R [field …])` in namespace ns-sym, as defns over the model's
   record (translate/record-head, `CljM.mapToRec`): `map->R` as Jolt's, a record of R's class
   with its fields from the map (nil where absent) then the map's other entries in its order;
   `->R` that on the map of its arguments. Nil when R is no loaded record of fields only."
  [ns-sym f]
  (when-let [{rname :name fields :fields} (try (record/record-parts f) (catch Exception _ nil))]
    (let [[ctor from-map] (record/constructor-names rname)
          c (ns-resolve (the-ns ns-sym) ctor)
          tag (when (var? c) (try (m/record-tag (apply @c (repeat (count fields) nil))) (catch Exception _ nil)))
          ks (mapv keyword fields)]
      (when tag
        {ctor (list 'defn ctor fields (list tr/record-head tag ks (apply array-map (interleave ks fields))))
         from-map (list 'defn from-map '[m] (list tr/record-head tag ks 'm))}))))

(defn- refine-defn
  "The predicate defn `(defn Name? [v] pred)` that `(refine Name ...)` expands to in `ns-sym`
   (matching writ.spec/refine and writ.spec.prop/refine-pred), or nil."
  [ns-sym f]
  (let [[h nm binder pred] f
        v (try (ns-resolve (the-ns ns-sym) h) (catch Exception _ nil))]
    (when (and (var? v) (= 'writ.spec (ns-name (:ns (meta v)))) (= 'refine (:name (meta v)))
               (simple-symbol? nm))
      (let [[x base p] (if (vector? binder)
                         (when (= 2 (count binder)) [(first binder) (second binder) pred])
                         ['x binder true])
            refine-pred (requiring-resolve 'writ.spec.prop/refine-pred)]
        (when (simple-symbol? x)
          (let [[_ p'] (refine-pred x base p)
                pname (symbol (str nm "?"))]
            {pname (list 'defn pname [x] p')}))))))

(defn- source-defns
  "{name form} of the top-level forms `fs` of namespace ns-sym: its defns and defs, a closed
   multimethod as the one defn writ reads it as (writ.multi/expand-forms; a namespace it does
   not expand keeps its multimethods unread), a defrecord as its constructors (`record-defns`),
   and a `refine`'s generated predicate `Name?` (`refine-defn`);
   ::methods {name #{dispatch value}} of its defmethods."
  [ns-sym fs]
  (let [expanded (try (multi/expand-forms fs) (catch Exception _ fs))
        head? (fn [f hs] (and (seq? f) (hs (first f)) (symbol? (second f))))]
    (-> (reduce (fn [acc f]
                  (cond (head? f '#{defn defn- def}) (assoc acc (second f) f)
                        (head? f '#{defrecord}) (merge acc (record-defns ns-sym f))
                        (and (seq? f) (symbol? (first f)) (= "refine" (name (first f))))
                        (merge acc (refine-defn ns-sym f))
                        :else acc))
                {} expanded)
        (assoc ::methods (reduce (fn [acc f] (if (head? f '#{defmethod}) (update acc (second f) (fnil conj #{}) (nth f 2)) acc))
                                 {} fs)))))

(defn- read-ns-defns
  "{name form} of the defns and defs of namespace ns-sym's source file (`source-defns`), or
   {::unreadable detail} when the file does not read in full: a form the reader refuses leaves
   the rest unread, and a fn read before it could be redefined after, so none of the file is
   taken."
  [ns-sym]
  (or (get @ns-forms ns-sym)
      (let [defns (if-let [url (source-file ns-sym)]
                    (binding [*ns* (the-ns ns-sym) *read-eval* false]
                      (with-open [r (java.io.PushbackReader. (io/reader url))]
                        (let [eof (Object.)]
                          (loop [acc []]
                            (let [f (try (read {:eof eof :read-cond :allow} r)
                                         (catch Exception ex
                                           (let [line (:clojure.error/line (ex-data ex))]
                                             {::unreadable (str "could not read " url
                                                                (when line (str " at line " line))
                                                                ": " (ex-message ex))})))]
                              (cond (identical? f eof) (source-defns ns-sym acc)
                                    (and (map? f) (::unreadable f)) f
                                    :else (recur (conj acc f))))))))
                    {})]
        (swap! ns-forms assoc ns-sym defns)
        defns)))

(def ^:private writ-own
  "writ's own namespaces, whose fns (`same`, `unique-by?`, …) are not modelled."
  #"writ\.(spec|spec\.[a-z.-]+|prove.*|lean\..*|kernel\..*|solve.*|norm|law|types|check.*|book|bundle.*|core|ann|data|kind|quant|proposition|measure|match)")

(def ^:private writ-modelled
  "writ's own fns a law's body reaches as writ writes them, each modelled by its definition:
   `closed?`, which a refinement of (Closed {...}) states of the values it builds, and
   `indexed?`, which a refinement of (Index ...) states."
  (let [closed '(fn [v ks] (clojure.core/and (clojure.core/map? v)
                                             (clojure.core/every? (fn [k] (clojure.core/contains? ks k))
                                                                  (clojure.core/keys v))))
        indexed '(fn [k unique db]
                   (clojure.core/and
                    (clojure.core/map? db)
                    (clojure.core/every? (fn [e] (clojure.core/= (clojure.core/key e) (clojure.core/get (clojure.core/val e) k))) db)
                    (clojure.core/every? (fn [u]
                                           (clojure.core/let [ks (clojure.core/map u (clojure.core/vals db))]
                                             (clojure.core/= (clojure.core/count ks) (clojure.core/count (clojure.core/distinct ks)))))
                                         unique)))]
    {'writ.spec/closed? closed 'writ.spec.prop/closed? closed
     'writ.spec/indexed? indexed 'writ.spec.prop/indexed? indexed}))

(defn find-source
  "The source {:form (fn …) :ns ns-sym} of a plain `defn` var, read from its namespace's file,
   or nil. writ's own namespaces (but for `writ-modelled`) and `clojure.core` / `clojure.string`
   (which translate handles via core-ops / string-ops) are not read from source, while
   `clojure.set` and other namespaces are. Throws (:error) when the file does not read in full."
  [v]
  (let [nsym (ns-name (:ns (meta v)))
        q (symbol (str nsym) (str (:name (meta v))))]
    (if-let [f (writ-modelled q)]
      {:form f :ns 'clojure.core}
      (when-not (or (re-matches writ-own (str nsym))
                    (#{'clojure.core 'clojure.string} nsym))
      (let [defns (read-ns-defns nsym)]
        (when-let [why (::unreadable defns)]
          (unsupported! :error why))
        (when-let [f (get defns (:name (meta v)))]
          (when (and (#{'defn 'defn-} (first f))
                     ;; a multimethod is its source's methods only while they are all it has:
                     ;; a method added from elsewhere is not in the defn writ.multi read
                     (or (not (instance? clojure.lang.MultiFn @v))
                         (= (set (keys (methods @v))) (get-in defns [::methods (:name (meta v))]))))
            {:form (tr/defn->fn f) :ns nsym})))))))

(defn- data-form?
  "Is form f data that evaluates to itself: a literal, or a vector, map or set of them?"
  [f]
  (cond (or (nil? f) (boolean? f) (string? f) (m/round-trippable-kw? f) (integer? f)
            (and (double? f) (Double/isFinite f))) true
        (or (vector? f) (set? f)) (every? data-form? f)
        (map? f) (every? data-form? (mapcat identity f))
        :else false))

(defn- data-value?
  "Is evaluated value v constant data the translator accepts as a literal (including
   round-trippable keywords and symbols, valid Unicode scalar chars, and map entries,
   excluding defrecords)?"
  [v]
  (cond (or (nil? v) (boolean? v) (string? v) (m/round-trippable-kw? v) (m/round-trippable-sym? v)
            (m/valid-char? v) (integer? v) (and (double? v) (Double/isFinite v))) true
        (map-entry? v) (and (data-value? (key v)) (data-value? (val v)))
        (record? v) false
        (or (vector? v) (set? v)) (every? data-value? v)
        (map? v) (every? data-value? (mapcat identity v))
        :else false))

(defn find-constant
  "{:value v} of a var defined by `(def name data)` in its namespace's source file, `data` a
   literal or a vector, map or set of them, when the value loaded is that data; or by `(def
   name init)`, init code, when the value loaded is such data and init, evaluated in the
   namespace, gives it still; else nil. A def whose value is not data, or whose source no
   longer gives the value loaded, is not read.
   writ's own namespaces are not modelled. A var marked `:writ.lean.clj-model.literal/shared`
   (the model checker's reachable set, writ.spec.model-states) is its value, {:shared true}:
   the translator defines it once as a constant (writ.lean.clj-model.literal)."
  [v]
  (let [nsym (ns-name (:ns (meta v)))]
    (if (:writ.lean.clj-model.literal/shared (meta v))
      {:value @v :shared true}
      (when-not (re-matches writ-own (str nsym))
        (let [defns (read-ns-defns nsym)
              f (get defns (:name (meta v)))]
          (when (and (seq? f) (= 'def (first f)) (<= 3 (count f) 4))
            (let [init (last f)]
              (cond (data-form? init) (when (= init @v) {:value @v})
                    ;; data computed by code, `(def nodes (set (range n)))`: its value, while
                    ;; the source computes that value still
                    (data-value? @v) (when (= @v (try (binding [*ns* (the-ns nsym)] (eval init))
                                                      (catch Throwable _ ::unread)))
                                       {:value @v})))))))))

(defn- guarded-source
  "Source `src` ({:form (fn …) :ns}) of a fn whose calls must meet `requires`, a form `(fn
   [params] test)` read fully qualified: `(fn [x…] (if (requires x…) (src x…) (throw …)))`,
   as writ's wrapping of a component's fn throws when its :requires is false (or throws)
   before the fn runs. A call of another arity throws, as writ's requires applied to it
   does."
  [src requires]
  (let [[_ params] requires]
    (when-not (and (vector? params) (not-any? #{'&} params))
      (unsupported! :unsupported-form (str "a :requires that is not (fn [params] test): " (pr-str requires))))
    (let [xs (mapv #(symbol (str "arg__" %)) (range (count params)))]
      (assoc src :form (list 'fn xs (list 'if (list* requires xs)
                                          (list* (:form src) xs)
                                          '(throw (ex-info "a component's :requires is not met" {}))))))))

(defn requires-override
  "The callees source override that guards each fn of `guards` ({qualified-sym requires-form})
   by its :requires (`guarded-source`), its other sources found as `find-source` finds them."
  [guards]
  {:variant (str "requires-" (mod (hash guards) 1000000007))
   :source (fn [v]
             (let [q (symbol (str (ns-name (:ns (meta v)))) (str (:name (meta v))))]
               (when-let [rq (get guards q)]
                 (when-let [src (find-source v)]
                   (guarded-source src rq)))))})

(defn forget-sources!
  "Drop the cached source files (a check reads them afresh)."
  []
  (reset! ns-forms {}))

(defn read-namespaces
  "The namespaces whose source files were read since the last forget-sources!, sorted."
  []
  (vec (sort (keys @ns-forms))))

(defn- plain-type [t]
  (cond (symbol? t) (symbol (name t))
        (seq? t) (apply list (map plain-type t))
        (map? t) (update-vals t plain-type)
        :else t))

(defn- refinement-in [t tenv]
  (when (symbol? t) (get-in tenv [:writ.spec/refines (symbol (name t))])))

(defn- data-in [t tenv]
  (let [h (if (seq? t) (first t) t)
        d (get tenv h)]
    (when (and d (map? d) (:ctors d) (not (:tvar d)))
      [d (if (seq? t) (vec (rest t)) [])])))

(defn- subst-type [t m]
  (cond (symbol? t) (get m t t)
        (seq? t) (apply list (map #(subst-type % m) t))
        :else t))

(defn record-built?
  "Is refinement r a defrecord's record type (writ.spec/record-type): its values `(map->R m)`
   of its base's values m?"
  [r]
  (and (:record r) (symbol? (:build r)) (= (str "map->" (:name r)) (name (:build r)))))

(defn contains-float-type?
  "Does type t (through refinements and data types) mention Double/Float (whose runtime
   conformer is number?, accepting integers outside the Float codec)?"
  [t tenv & [seen]]
  (let [t (if (symbol? t) (plain-type t) t)
        seen (or seen #{})]
    (cond
      ('#{Double Float Double! Float!} t) true
      (and (symbol? t) (refinement-in t tenv) (not (seen t)))
      (contains-float-type? (:base (refinement-in t tenv)) tenv (conj seen t))
      (data-in t tenv)
      (let [[d args] (data-in t tenv)
            h (if (seq? t) (first t) t)]
        (or (boolean (some #(contains-float-type? % tenv seen) args))
            (and (not (seen h))
                 (let [seen' (conj seen h) m (zipmap (:params d) args)]
                   (boolean (some (fn [{:keys [fields]}]
                                    (some #(contains-float-type? (subst-type % m) tenv seen') fields))
                                  (vals (:ctors d))))))))
      (seq? t) (boolean (some #(contains-float-type? % tenv seen) (rest t)))
      (map? t) (boolean (some #(contains-float-type? % tenv seen) (vals t)))
      :else false)))

(def ^:private build-safe-scalars
  '#{Nat Int Bool String})

(defn- describe-unsafe-build-type [t head tenv]
  (cond
    ('#{Double Float Double! Float!} t) "Double/Float (its values may be integers)"
    ('#{Keyword Symbol} t) (str t " (may include non-round-trippable names)")
    ('#{Any Any!} t) "Any"
    (or (= 'Fn t) (= '-> head)) "a function type"
    (data-in t tenv) "a data type (namespaced constructor keywords)"
    ('#{Vec Tuple & List} head) (str "a sequence/vector type (" head ", which may include map entries or seqs)")
    (= 'Set head) "a Set type"
    ('#{Map Index} head) (str "an ordered map codec (" head ")")
    :else (str "an unsupported :build base type (" (pr-str t) ")")))

(defn build-unsafe-reason
  "Why type `t` is not safe as the base of a non-record `:build` refinement, or nil.
   Enforces a positive allowlist: `Nat`/`Int`/`Bool`/`String`, round-trippable literal types,
   non-record refinements over allowed bases, record maps whose values are allowed (builders
   still checked by `safe-record-builder?`), and `Opt`/`Or` of allowed types."
  [t tenv & [seen]]
  (let [t (if (symbol? t) (plain-type t) t)
        seen (or seen #{})
        head (when (seq? t) (plain-type (first t)))]
    (cond
      (build-safe-scalars t) nil
      (kind/literal-type? t)
      (when (and (keyword? t) (not (m/round-trippable-kw? t)))
        "a non-round-trippable keyword literal")
      (and (symbol? t) (refinement-in t tenv))
      (if (seen t)
        "a cyclic refinement"
        (let [r (refinement-in t tenv)]
          (if (or (:record r) (record-built? r))
            "a defrecord type"
            (build-unsafe-reason (:base r) tenv (conj seen t)))))
      (map? t) (some #(build-unsafe-reason % tenv seen) (vals t))
      (and (seq? t) ('#{Opt Or} head)) (some #(build-unsafe-reason % tenv seen) (rest t))
      :else (describe-unsafe-build-type t head tenv))))

(defn contains-record-type?
  "Does type `t` (through refinements) contain a map/record type?"
  [t tenv & [seen]]
  (let [t (if (symbol? t) (plain-type t) t)
        seen (or seen #{})]
    (cond
      (map? t) true
      (and (symbol? t) (refinement-in t tenv) (not (seen t)))
      (contains-record-type? (:base (refinement-in t tenv)) tenv (conj seen t))
      (seq? t) (boolean (some #(contains-record-type? % tenv seen) (rest t)))
      :else false)))

(def ^:private record-ctor-syms '#{CljM.V.vrec CljM.mapToRec})

(defn- check-builder-body! [body]
  (when (some record-ctor-syms (tree-seq coll? seq body))
    (throw (ex-info "builder constructs a defrecord" {::unsafe-builder true}))))

(defn- builder-call-checker [inline-src seen]
  (letfn [(check-call-var [w form]
            (if-let [{src-form :form src-ns :ns} (inline-src w)]
              (fn [atoms]
                (let [k [w (count atoms)]]
                  (when-not (@seen k)
                    (vswap! seen conj k)
                    (check-builder-body!
                     (:body (tr/translate src-form src-ns nil {:arity (count atoms)
                                                               :call-var check-call-var}))))
                  '(Option.some CljM.V.vnil)))
              (if (#{'clojure.core 'clojure.string} (ns-name (:ns (meta w))))
                (tr/refuse! :unmodelled-fn form)
                (tr/refuse! :no-source form))))]
    check-call-var))

(defn safe-record-builder?
  "Verify that `:build` symbol `b` of refinement `r` resolves cleanly in `spec-ns` and
   translates via `clj-model` (with all transitive callees and inlined `def` constants)
   with zero `CljM.V.vrec`, record constructors, host interop, or unmodelled forms."
  [r spec-ns]
  (let [b (:build r)
        nsym (or (:spec-ns r) spec-ns)]
    (boolean
     (when (and (symbol? b) nsym (find-ns nsym))
       (let [v (try (ns-resolve (the-ns nsym) b) (catch Exception _ nil))]
         (when (and (var? v) (not (:macro (meta v))) (fn? @v))
           (let [find-src-var (requiring-resolve 'writ.lean.clj-model.callees/*find-source*)
                 find-const-var (requiring-resolve 'writ.lean.clj-model.callees/*find-constant*)
                 inline-src (requiring-resolve 'writ.lean.clj-model.callees/inline-source)
                 find-src (or @find-src-var find-source)
                 raw-const (or @find-const-var find-constant)
                 find-const (fn [cv] (when-let [c (raw-const cv)] (dissoc c :shared)))
                 check-call-var (builder-call-checker inline-src (volatile! #{}))]
             (try
               (with-bindings {find-src-var find-src
                               find-const-var find-const}
                 (check-builder-body!
                  (:body (tr/translate (list 'fn '[x__] (list b 'x__)) nsym nil
                                       {:arity 1 :call-var check-call-var})))
                 true)
               (catch Throwable _ false)))))))))
