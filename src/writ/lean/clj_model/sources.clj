(ns writ.lean.clj-model.sources
  "The source a law's callees are modelled from: a namespace's top-level defns, closed
   multimethods, defrecord constructors and refinement predicates read through `writ.source`
   (`find-source`), a def of constant data (`find-constant`), and a component's fns guarded
   by their :requires (`requires-override`). Moved from writ.lean.clj-model.laws; a refusal
   carries that namespace's ::reason, as before."
  (:require [writ.lean.clj-model :as m]
            [writ.lean.clj-model.translate :as tr]
            [writ.source :as source]
            [writ.spec.prop :as prop]))

(defn- unsupported! [kind msg]
  (throw (ex-info msg {:writ.lean.clj-model.laws/reason kind})))

(def ns-forms
  "Alias to `writ.source/ns-cache` so callers and tests inspecting it share one cache."
  source/ns-cache)

(defn record-defn
  "The constructor defn of defrecord entry `{:record rname :fields fields :kind :ctor|:map}`
   in namespace `ns-sym`, over the model's record (translate/record-head, `CljM.mapToRec`):
   `map->R` as Jolt's, a record of R's class with its fields from the map (nil where absent)
   then the map's other entries in its order; `->R` that on the map of its arguments. Nil when
   R is not a loaded record."
  [ns-sym nm {:keys [record fields kind]}]
  (let [c (ns-resolve (the-ns ns-sym) (symbol (str "->" record)))
        tag (when (var? c)
              (try (m/record-tag (apply @c (repeat (count fields) nil)))
                   (catch Exception _ nil)))
        ks (mapv keyword fields)]
    (when tag
      (if (= :ctor kind)
        (list 'defn nm fields (list tr/record-head tag ks (apply array-map (interleave ks fields))))
        (list 'defn nm '[m] (list tr/record-head tag ks 'm))))))

(def ^:private core-ns
  "Namespaces modelled directly by `writ.lean.clj-model.core-ops`, not from host source files."
  '#{clojure.core clojure.string})

(defn- refine-defn
  "The defn of its predicate `Name?` that `form`, a `(refine Name …)` of namespace `ns-sym`,
   expands to (writ.spec/refine), or nil when its head is some other refine."
  [ns-sym [head _ binder pred :as form]]
  (let [v (try (ns-resolve (the-ns ns-sym) head) (catch Exception _ nil))]
    (when (and (var? v) (= 'writ.spec (ns-name (:ns (meta v)))) (= 'refine (:name (meta v))))
      ;; (refine Name Base) is every value of Base
      (let [[x base pred] (if (vector? binder) [(first binder) (second binder) pred] ['x binder true])]
        (list 'defn (source/refine-pred-name form) [x] (second (prop/refine-pred x base pred)))))))

(defn found-defn
  "The defn of var name `nm` that `found`, a `writ.source` lookup, holds: the source's own, a
   defrecord's constructor, or a refinement's predicate; else nil."
  [{:keys [form record refine] nsym :ns} nm]
  (cond form form
        record (record-defn nsym nm record)
        refine (refine-defn nsym refine)))

(def ^:private writ-own
  "writ's own namespaces, whose fns (`same`, `unique-by?`, …) are not modelled."
  #"writ\.(spec|spec\.[a-z.-]+|prove.*|lean\..*|kernel\..*|solve.*|norm|law|types|check.*|book|bundle.*|core|ann|data|kind|quant|proposition|measure|match|source)")

(def ^:private writ-modelled
  "writ's own fns a law's body reaches as writ writes them, each modelled by its definition:
   `closed?`, which a refinement of (Closed {...}) states of the values it builds (an
   obligation that a step keeps a state Typed says it of the next state), `indexed?`, which a
   refinement of (Index ...) states, and `drive`, which runs an effects-as-values core on
   supplied replies (writ.spec.values/drive)."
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
                                         unique)))
        drive (list 'fn '[s step respond]
                    (list 'clojure.core/loop (with-meta '[s s reqs () n 0] {:fuel 1001})
                          (list 'clojure.core/cond
                                '(clojure.core/and (clojure.core/vector? s) (clojure.core/= :Done (clojure.core/first s)))
                                '{:result (clojure.core/second s)
                                  :requests (clojure.core/vec (clojure.core/reverse reqs))}
                                '(clojure.core/>= n 1000)
                                '{:error (clojure.core/str "the core did not finish in " 1000 " steps")
                                  :requests (clojure.core/vec (clojure.core/reverse reqs))}
                                '(clojure.core/and (clojure.core/vector? s) (clojure.core/= :Do (clojure.core/first s))
                                                   (clojure.core/= 3 (clojure.core/count s)))
                                '(recur (step (clojure.core/nth s 2) (respond (clojure.core/second s)))
                                        (clojure.core/cons (clojure.core/second s) reqs)
                                        (clojure.core/inc n))
                                :else
                                {:error (list 'clojure.core/str "a step is [:Do request state] or [:Done result], had "
                                              (list tr/pr-str-head 's))
                                 :requests '(clojure.core/vec (clojure.core/reverse reqs))})))]
    {'writ.spec/closed? closed
     'writ.spec.prop/closed? closed
     'writ.spec/indexed? indexed
     'writ.spec.prop/indexed? indexed
     'writ.spec/drive drive
     'writ.spec.values/drive drive}))

(defn writ-modelled-source
  "The modelled source {:form (fn …) :ns 'clojure.core} for one of writ's own modelled fns
   (`writ-modelled`), or nil."
  [v]
  (let [q (symbol (str (ns-name (:ns (meta v)))) (str (:name (meta v))))]
    (when-let [f (writ-modelled q)]
      {:form f :ns 'clojure.core})))

(defn find-source
  "The source {:form (fn …) :ns ns-sym} of a plain `defn` var, closed multimethod,
   defrecord constructor, or refinement predicate, read from its var's classpath file via
   `writ.source/var-defn`
   with `{:classpath-only? true}`, or nil. `clojure.core`, `clojure.string`, and writ's
   own namespaces are not modelled from source, but for the fns of `writ-modelled`.
   Throws (:error) when the file does not read in full."
  [v]
  (or (writ-modelled-source v)
      (let [nsym (ns-name (:ns (meta v)))
            nm (:name (meta v))]
        (when-not (or (core-ns nsym) (re-matches writ-own (str nsym)))
          (let [found (source/var-defn v {:classpath-only? true})]
            (when (source/unreadable? found)
              (unsupported! :error (::source/unreadable found)))
            (when-let [f (found-defn found nm)]
              {:form (tr/defn->fn f) :ns nsym}))))))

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
   excluding defrecords and sorted maps and sets)?"
  [v]
  (cond (or (nil? v) (boolean? v) (string? v) (m/round-trippable-kw? v) (m/round-trippable-sym? v)
            (m/valid-char? v) (integer? v) (and (double? v) (Double/isFinite v))) true
        (map-entry? v) (and (data-value? (key v)) (data-value? (val v)))
        (or (record? v) (m/sorted-coll? v)) false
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
        (let [defns (source/read-ns-defns nsym)
              f (when-not (source/unreadable? defns) (get defns (:name (meta v))))]
          (when (and (seq? f) (= 'def (first f)) (<= 3 (count f) 4))
            (let [init (last f)]
              (cond (data-form? init) (when (and (= init @v) (data-value? @v)) {:value @v})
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
    (when-not (and (vector? params) (not (source/variadic? params)))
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
  (source/forget-sources!))

(defn read-namespaces
  "The namespaces whose source files were read since the last forget-sources!, sorted."
  []
  (source/read-namespaces))
