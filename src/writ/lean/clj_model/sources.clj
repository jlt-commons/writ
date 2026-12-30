(ns writ.lean.clj-model.sources
  "The source a law's callees are modelled from: a namespace's top-level defns read from its
   file (`find-source`), a def of constant data (`find-constant`), and a component's fns
   guarded by their :requires (`requires-override`). Moved from writ.lean.clj-model.laws; a
   refusal carries that namespace's ::reason, as before."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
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
   or nil. writ's own namespaces (but for `writ-modelled`) and `clojure.*` namespaces (which
   translate handles via core-ops / string-ops) are not read from source. Throws (:error) when
   the file does not read in full."
  [v]
  (let [nsym (ns-name (:ns (meta v)))
        q (symbol (str nsym) (str (:name (meta v))))]
    (if-let [f (writ-modelled q)]
      {:form f :ns 'clojure.core}
      (when-not (or (re-matches writ-own (str nsym))
                    (str/starts-with? (str nsym) "clojure."))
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
  (cond (or (nil? f) (boolean? f) (string? f) (keyword? f) (integer? f)
            (and (double? f) (Double/isFinite f))) true
        (or (vector? f) (set? f)) (every? data-form? f)
        (map? f) (every? data-form? (mapcat identity f))
        :else false))

(defn- data-value?
  "Is evaluated value v constant data the translator accepts as a literal (including symbols and
   chars, which are not self-evaluating as forms)?"
  [v]
  (cond (or (nil? v) (boolean? v) (string? v) (keyword? v) (symbol? v) (char? v) (integer? v)
            (and (double? v) (Double/isFinite v))) true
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
