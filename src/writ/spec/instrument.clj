(ns writ.spec.instrument
  "Why a value is not of its type, and `instrument`, which wraps a
  target's fns with their signatures' runtime checks."
  (:require [clojure.java.io :as io]
            [clojure.walk :as walk]
            [clojure.string :as str]
            [writ.arity :as arity]
            [writ.book :as book]
            [writ.lower :as l]
            [writ.spec.surface :refer [fail! one-line-helpers parse-sig proofs rederive registry source-url]]
            [writ.spec.prop :refer [conformer conforms? head? plain refinement]]
            [writ.spec.laws :refer [*in-code* eval-in qualify]]
            [writ.spec.static :refer [erase ns-names refines-of]]
            [writ.spec.calls :refer [call-graph]]
            [writ.spec.graph :refer [arg-var]]
            [writ.spec.fit :refer [type-env-of]]
            [writ.spec.plan :refer [sig-str]]
            [writ.spec.wraps :as wraps]))

(declare broken-rule)

(defn- run-rule
  "Form f run in spec-ns with env binding its names: {:ok value}, or
  {:thrown message}."
  [spec-ns f env]
  (try (let [ks (vec (keys env))]
         {:ok (apply (eval-in spec-ns (list 'fn ks f))
                     (map env ks))})
       (catch Throwable e {:thrown (or (ex-message e) (str e))})))

(defn- rule-holds?
  "Form f runs in spec-ns, with env, to a truthy value."
  [spec-ns f env]
  (let [r (run-rule spec-ns f env)]
    (and (contains? r :ok) (boolean (:ok r)))))

(defn- single-arg-fn-body
  "[param body] of a fn form of one param and one body expression, else nil."
  [f]
  (when (and (seq? f) (contains? '#{fn fn*} (first f)) (vector? (second f))
             (= 1 (count (second f))) (= 3 (count f)))
    [(first (second f)) (nth f 2)]))

(defn- element-key
  "The key x sits under in the map coll-form, or (vals m), runs to, else nil."
  [spec-ns env coll-form x]
  (let [c (:ok (run-rule spec-ns (if (and (seq? coll-form) (= 'vals (first coll-form))) (second coll-form) coll-form) env))]
    (when (map? c) (first (keep (fn [[k v]] (when (or (= v x) (= [k v] x)) k)) c)))))

(defn- first-breaking
  "The first element of xs that breaks (every? pf xs), or that (not-any?
  pf xs) finds, as h says.  A pf that throws breaks every?."
  [h pf xs]
  (first (filter #(let [b (try (boolean (pf %)) (catch Throwable _ (= 'every? h)))]
                    (if (= 'every? h) (not b) b))
                 (seq xs))))

(defn- quantifier-breach
  "Where (every? f coll) or (not-any? f coll), form, breaks: the element
  that breaks it, then inside f's body for every?."
  [spec-ns helpers form env depth]
  (let [[h f coll] form
        pf (:ok (run-rule spec-ns f env))
        xs (:ok (run-rule spec-ns coll env))
        bad (when (and (ifn? pf) (seqable? xs))
              (first-breaking h pf xs))]
    (when (some? bad)
      (let [[y] (single-arg-fn-body f)
            at {:at (if (and (seq? coll) (= 'vals (first coll))) (second coll) coll)
                :key (element-key spec-ns env coll bad) :elem bad :as y}]
        (if-let [[y body] (single-arg-fn-body f)]
          (let [env2 (assoc env y bad)]
            (if (= 'every? h)
              (cons at (or (broken-rule spec-ns helpers body env2 (inc depth)) [{:rule body :env env2}]))
              [at {:rule body :env env2 :holds true}]))
          [at {:rule (list f bad) :env env :holds (= 'not-any? h)}])))))

(defn- broken-rule
  "Where in predicate form, with env binding its names, the value breaks
  it: [{:rule form :at note} ...] from the outside in, ending at the
  clause that is false.  A spec helper of one expression is read through,
  `and` to the clause that fails, `every?` and `not-any?` to the element
  that breaks them.  nil when it holds or cannot be followed."
  [spec-ns helpers form env depth]
  (when (and (< depth 8) (seq? form))
    (let [h (first form)]
      (cond
        (and (contains? helpers h) (= (count (first (get helpers h))) (count (rest form))))
        (let [[params body] (get helpers h)]
          (broken-rule spec-ns helpers (walk/postwalk-replace (zipmap params (rest form)) body) env (inc depth)))

        (= 'and h)
        (some (fn [c] (when-not (rule-holds? spec-ns c env)
                        (or (broken-rule spec-ns helpers c env (inc depth)) [{:rule c :env env}])))
              (rest form))

        (and (contains? '#{every? not-any?} h) (= 3 (count form)))
        (quantifier-breach spec-ns helpers form env depth)

        :else nil))))

(defn- shown-value
  "x printed, cut to 160 characters."
  [x]
  (let [s (pr-str x)] (if (> (count s) 160) (str (subs s 0 157) "...") s)))

(defn- rule-part-value
  "Form f run in spec-ns with env, printed, or what it threw."
  [spec-ns f env]
  (try (let [ks (vec (keys env))]
         (pr-str (apply (eval-in spec-ns (list 'fn ks f))
                        (map env ks))))
       (catch Throwable e (str "threw: " (ex-message e)))))

(defn- broken-rule-text
  "What broken-rule's steps say: the clause that is false, where in the
  value, and what its parts are."
  [spec-ns steps]
  (let [{:keys [rule env holds]} (last steps)]
    (str "it breaks " (pr-str rule) (when holds ", which must not hold")
         (apply str (for [{:keys [at key elem as]} (butlast steps) :when at]
                      (str ", at " (pr-str at) (when (some? key) (str " key " (pr-str key)))
                           ", " (if as (str as " = ") "the element ") (shown-value elem))))
         (apply str (for [a (rest rule)
                          :when (and (seq? a) (not (contains? '#{fn fn*} (first a))))]
                      (str ", " (pr-str a) " => " (rule-part-value spec-ns a env)))))))

(defn- why-not
  "Which rule of its refinement v breaks, when t is one: the clause that
  is false, where in v, and what its parts are.  nil otherwise."
  [t v tenv]
  (let [t (plain t)]
    (when-let [{:keys [base pred-form var spec-ns]} (refinement t tenv)]
      (cond
        (not (conforms? base v tenv)) (why-not base v tenv)
        (and pred-form spec-ns)
        (when-let [steps (seq (broken-rule spec-ns (one-line-helpers spec-ns) pred-form {var v} 0))]
          (broken-rule-text spec-ns steps))))))

;; --- instrument --------------------------------------------------------------

(def ^:private originals (atom {}))

(defn- wrap-var!
  "Put wrapper w in var v's place, noting the fn it held (writ.spec.wraps too)."
  [v w]
  (swap! originals assoc v @v)
  (wraps/noted! v w @v)
  (alter-var-root v (constantly w)))

(defn- arg-names [v n]
  (let [al (first (filter #(= n (count (take-while (fn [p] (not= '& p)) %)))
                          (:arglists (meta v))))]
    (vec (or al (map #(symbol (str "arg" %)) (range n))))))

(defn- check-args!
  "Fail unless each of args meets its param type in sig, as conformers
  oks check them, fits one of a fn of several anns' clauses (fits, those
  it does), and the args together meet requires."
  [nm sig oks argn requires fits args]
  (doseq [[i t ok? a] (map vector (range) (:params sig) oks args)]
    (when-not (ok? a)
      (fail! "`" nm "` argument " (inc i) " (" (nth argn i (str "arg" i)) ") expects "
             (pr-str t) ", got " (pr-str a))))
  (when (and (seq (:clauses sig)) (empty? fits))
    (fail! "`" nm "` is called with " (pr-str (vec args)) ", which fit none of its anns: "
           (str/join ", " (map sig-str (:clauses sig)))))
  (when (and requires (not ((:f requires) args)))
    (fail! "`" nm "` requires " (pr-str (:test requires)) ", but is called with " (pr-str (vec args)))))

(defn- check-result!
  "Fail unless r, returned for args, meets sig's return type, as ret?
  checks it, and ensures.  A fn of several anns' result fits one of the
  clauses its args fit (fits); which state a step lands in is its edge
  law's to say."
  [nm sig tenv {:keys [ret? fits]} ensures args r]
  (let [rts (if (seq fits) (distinct (map :ret fits)) [(:ret sig)])]
    (when-not (if (seq fits) (some #((:ret? %) r) fits) (ret? r))
      (let [rt (if (next rts) (apply list 'Or rts) (first rts))]
        (fail! "`" nm "` returns " (pr-str rt) ", but returned " (pr-str r)
               " for arguments " (pr-str (vec args))
               (when-let [w (try (why-not rt r tenv) (catch Throwable _ nil))]
                 (str ": " w))))))
  (when (and ensures (not ((:f ensures) (concat args [r]))))
    (fail! "`" nm "` returns " (pr-str r) " for arguments " (pr-str (vec args))
           ", which breaks its :ensures " (pr-str (:test ensures)))))

(defn- checked
  ([nm f sig tenv argn] (checked nm f sig tenv argn nil))
  ([nm f sig tenv argn {:keys [requires ensures assumed]}]
   (let [;; the signature's checks, compiled at the first call
         params? (delay (mapv #(conformer % tenv) (:params sig)))
         ret? (delay (conformer (:ret sig) tenv))
         ;; a fn of several anns: each one's checks
         clauses (delay (for [c (:clauses sig)]
                          (assoc c :params? (mapv #(conformer % tenv) (:params c))
                                   :ret? (conformer (:ret c) tenv))))]
   (fn [& args]
     (if (and assumed (not *in-code*))
       ;; writ's own call, or the dependency calling itself
       (apply f args)
       (let [fits (when (seq (:clauses sig))
                    (filter (fn [c] (every? true? (map #(%1 %2) (:params? c) args))) @clauses))]
         (check-args! nm sig @params? argn requires fits args)
         ;; a target fn runs as code, whoever called it; an assumed fn
         ;; runs as the dependency's own
         (let [r (binding [*in-code* (not assumed)] (apply f args))]
           (check-result! nm sig tenv {:ret? @ret? :fits fits} ensures args r)
           r)))))))

(defn- default-proof-ns [spec-ns]
  (let [n (name spec-ns)]
    (symbol (if (str/ends-with? n "-spec")
              (str (subs n 0 (- (count n) 5)) "-proof")
              (str n "-proof")))))

(defn- ns-resource [ns-sym]
  (let [base (-> (name ns-sym) (str/replace "-" "_") (str/replace "." "/"))]
    (or (io/resource (str base ".clj")) (io/resource (str base ".cljc")))))

(defn- proof-entry
  "The proof namespace of a spec: opts :proof names it (false for none),
  or it is found by name; nil when there is none."
  [spec-ns proof]
  (let [p (if (some? proof) proof (default-proof-ns spec-ns))]
    (when (and p (or (some? proof) (ns-resource p)))
      (require p)
      (let [pe (or (get @proofs p)
                   (fail! "`" p "` is not a proof namespace: it has no `(proof-of " spec-ns ")` form"))]
        (when-not (= spec-ns (:proves pe))
          (fail! "`" p "` proves `" (:proves pe) "`, not `" spec-ns "`"))
        (assoc pe :ns p)))))

(declare unwritten?)

(defn- components-of
  "The signed fns of the specs e :uses, each a component the spec builds
  on: {qualified-fn {:sig :requires :spec}}.  Its signature in base
  types, since a refinement is the used spec's to check; its :requires
  read as that spec reads it, against its own target and helpers."
  [e]
  (into {}
        (for [dep (:uses e)
              :let [_ (require dep)
                    de (get @registry dep)
                    dt (:target de)]
              :when (and de (not (unwritten? dt)))
              :let [_ (require dt)
                    refs (refines-of de)]
              [nm sig] (:anns de)
              :let [q (symbol (str dt) (str nm))
                    rq (get-in de [:contracts nm :requires])]]
          [q {:sig (erase sig refs)
              :spec dep
              :requires (when rq
                          (let [form (qualify rq (set (second rq)) (set (keys (ns-publics (the-ns dt))))
                                              (set (keys (ns-interns (the-ns dep)))) dt dep)]
                            {:test (nth rq 2)
                             :form form
                             :f (let [g (eval-in dep form)] #(apply g %))}))}])))

(defn component-laws
  "A law per signed fn of the target that calls, itself or through the
  target's own fns, a component's fn with a :requires: that it never
  throws, the :requires broken among the ways to throw.  Tested, a broken
  :requires fails where the call is made; proved, every call meets it."
  [e]
  (let [cs (:writ.spec/components e)
        guarded (set (keep (fn [[q c]] (when (:requires c) q)) cs))
        target (:target e)]
    (when (seq guarded)
      (let [g (try (call-graph target) (catch Throwable _ {}))
            reach (fn [f] (loop [todo [f], seen #{}]
                            (if-let [x (first todo)]
                              (if (contains? seen x)
                                (recur (rest todo) seen)
                                (recur (concat (rest todo) (get g x)) (conj seen x)))
                              seen)))]
        (vec (for [[f {:keys [params]}] (sort-by (comp str key) (:anns e))
                   :let [hit (sort-by str (filter guarded (reach f)))]
                   :when (seq hit)
                   :let [avs (reduce (fn [acc [i t]] (conj acc (arg-var t i (set acc)))) [] (map-indexed vector params))]]
               {:name (symbol (str f ":keeps-requires"))
                :kind :keeps-requires
                :oid (str "requires." f)
                :prop (list 'forall (vec (interleave avs params)) (list 'vector? [(apply list f avs)]))
                :explain (str "`" f "` calls " (str/join ", " (map #(str "`" % "`") hit))
                              ", and must meet each one's :requires")
                :total true
                :guard-law true}))))))

(defn with-uses
  "e with the types of the specs it builds on, which may be named in it:
  their refinements, read in their own namespaces, under its own."
  [e]
  (let [deps (keep #(do (require %) (when-let [de (get @registry %)] [% de])) (:uses e))
        own (set (map :name (:refines e)))
        ;; the graph again, with the used specs' types among the states
        done (fn [e]
               (let [e (if (seq deps) (rederive e) e)]
                 (when-let [g (:graph-error e)]
                   (throw (ex-info g {:writ/error true})))
                 e))]
    (done (cond-> e
      (seq deps) (assoc :writ.spec/uses-refines (vec (for [[d de] deps, r (:refines de)
                                                 :when (not (contains? own (:name r)))]
                                             ;; read in its own spec: its predicate
                                             ;; may name that spec's helpers
                                             (assoc r :spec-ns d)))
                        ;; their data types, which the target's code takes
                        ;; apart too, for its static check
                        :writ.spec/uses-data (vec (distinct (mapcat (comp :data second) deps)))
                        :writ.spec/uses-tenv (reduce (fn [acc [d de]]
                                              (merge-with #(if (map? %1) (merge %1 %2) %2)
                                                          acc (type-env-of de d)))
                                            {} deps))))))

;; Pure library fns whose signatures a spec need not write: a call the
;; target or the spec makes to one is typed and checked as if the spec
;; assumed it, and the report names it among the assumptions.  A spec's
;; own assume of the same fn stands over it.  A fn with overloads of
;; different types (Math/abs, Math/max) or regex arguments (str/split) is
;; left out: no one signature says it.
(def ^:private prelude-sigs
  '{clojure.string/trim         [String -> String]
    clojure.string/triml        [String -> String]
    clojure.string/trimr        [String -> String]
    clojure.string/trim-newline [String -> String]
    clojure.string/lower-case   [String -> String]
    clojure.string/upper-case   [String -> String]
    clojure.string/capitalize   [String -> String]
    clojure.string/reverse      [String -> String]
    clojure.string/blank?       [String -> Bool]
    clojure.string/starts-with? [String String -> Bool]
    clojure.string/ends-with?   [String String -> Bool]
    clojure.string/includes?    [String String -> Bool]
    Math/sqrt   [Double -> Double]
    Math/cbrt   [Double -> Double]
    Math/exp    [Double -> Double]
    Math/log    [Double -> Double]
    Math/log10  [Double -> Double]
    Math/sin    [Double -> Double]
    Math/cos    [Double -> Double]
    Math/tan    [Double -> Double]
    Math/atan   [Double -> Double]
    Math/floor  [Double -> Double]
    Math/ceil   [Double -> Double]
    Math/pow    [Double Double -> Double]
    Math/hypot  [Double Double -> Double]
    Math/atan2  [Double Double -> Double]})

(defn- prelude-called
  "The prelude's signatures of the fns the spec or its target calls, read
  in their sources as their ns forms name them."
  [spec-ns target]
  (let [names (for [n [spec-ns target]
                    :let [fs (try (book/read-forms (source-url n)) (catch Throwable _ nil))
                          {:keys [aliases refers]} (ns-names (first (filter #(head? % "ns") fs)))]
                    f (remove #(head? % "ns") fs)
                    x (tree-seq coll? seq f)
                    :when (symbol? x)]
                (cond
                  (nil? (namespace x)) (get refers x)
                  (l/host-member? x) (l/host-name x)
                  :else (if-let [lib (get aliases (symbol (namespace x)))]
                          (symbol (str lib) (name x))
                          x)))]
    (into {} (for [q (distinct names)
                   :let [sig (get prelude-sigs q)]
                   :when sig]
               [q (parse-sig (str "the prelude's " q) sig)]))))

(defn- with-arities
  "Entry e with each ann and contract of a multi-arity target fn kept
  under the arity it signs, and the target's multi-arity fns as
  :writ.spec/arities {f #{n}}."
  [{:keys [target] :as e}]
  (let [multi (or (some-> (try (source-url target) (catch Throwable _ nil))
                          book/read-forms arity/multi)
                  {})
        [anns contracts] (arity/signed-arities (:anns e) (:contracts e) multi)]
    (cond-> (assoc e :anns anns :contracts contracts)
      (seq multi) (assoc :writ.spec/arities multi))))

(defn entry
  ([spec-ns target] (entry spec-ns target nil))
  ([spec-ns target proof]
   (require spec-ns)
   (let [e (get @registry spec-ns)]
     (when-not e
       (fail! "`" spec-ns "` is not a spec namespace: it has no `(spec target-ns)` form"))
     (let [e (assoc (if target (assoc e :target target) e) :writ.spec/ns spec-ns)]
       (require (:target e))
       (let [e (with-arities e)]
       ;; a component the spec builds on is taken at its own spec: its fns
       ;; typed by their signatures, checked against their :requires where
       ;; the code calls them, and left to that spec's proved laws in the
       ;; proofs here, not unfolded
       (let [cs (components-of e)
             e (cond-> (with-uses e)
                 (seq cs) (assoc :writ.spec/components cs
                                 :assumes (merge (into {} (for [[q c] cs] [q (:sig c)])) (:assumes e))))
             pre (apply dissoc (prelude-called spec-ns (:target e)) (keys (:assumes e)))]
         (cond-> (assoc e :writ.spec/proof (proof-entry spec-ns proof))
           (seq pre) (assoc :assumes (merge pre (:assumes e)) :writ.spec/prelude (set (keys pre))))))))))

(defn assumed-var
  "The var of an assumed fn, its namespace loaded, or nil.  A host member
  has no var: its value, when it resolves."
  [q]
  (try (if (l/host-member? q) (eval q) (requiring-resolve q)) (catch Throwable _ nil)))

(defn- recommended-vars [e]
  (for [[nm {:keys [params test]}] (:recommends e)
        :let [v (get (ns-interns (the-ns (:writ.spec/ns e))) nm)]]
    (do
      (when-not (and v (fn? @v))
        (fail! "recommends " nm " names an unknown or non-function spec helper"))
      (when-not (and (= 1 (count (:arglists (meta v))))
                     (= (count params) (count (first (:arglists (meta v)))))
                     (not-any? #{'&} (first (:arglists (meta v)))))
        (fail! "recommends " nm " requires a helper with a single fixed arity of "
               (count params) " argument(s)"))
      (let [q (qualify (list 'fn params test) (set params) (set (keys (ns-publics (the-ns (:target e)))))
                       (set (keys (ns-interns (the-ns (:writ.spec/ns e))))) (:target e) (:writ.spec/ns e))
            pred (eval-in (:writ.spec/ns e) q)]
        [v nm params test pred]))))

(defn- recommended [nm params test pred f]
  (fn [& args]
    (when-not (= (count args) (count params))
      (fail! "recommends " nm " expects " (count params) " argument(s), but was called with "
             (pr-str (vec args))))
    (let [r (apply f args)
          ok (try
               (apply pred args)
               (catch Throwable e
                 (throw (ex-info (str "recommends " nm " predicate " (pr-str test)
                                      " threw for arguments " (pr-str (vec args))
                                      ": " (ex-message e))
                                 {:writ/error true :recommends nm :args (vec args) :predicate test}
                                 e))))]
      (when-not ok
        (fail! "recommends " nm " " (pr-str test) ", but was called with " (pr-str (vec args))))
      r)))

(defn- signed-vars
  "{fn-name {n [ann-key sig]}} of anns: a fn of one arity under n nil, a
  multi-arity fn's arities, each signed as f%n, under their n."
  [e anns]
  (reduce (fn [m [k sig]]
            (let [[b n] (arity/split-name k)]
              (if (and b (contains? (get-in e [:writ.spec/arities b]) n))
                (assoc-in m [b n] [k sig])
                (assoc-in m [k nil] [k sig]))))
          {} anns))

(defn wrap!
  "Wrap signed and recommended fns not already wrapped; returns newly wrapped vars.
  One wrap! or unwrap! at a time: two checks wrapping one var at once would each find
  it unwrapped, and the second would note the first's wrapper as the original fn."
  [{:keys [target anns assumes] :as e}]
  (let [tenv (type-env-of e (:writ.spec/ns e))
        recs (vec (recommended-vars e))]
    (locking originals
      (vec (concat
             (for [[nm by-n] (signed-vars e anns)
                   :let [v (ns-resolve (the-ns target) nm)]
                   :when (and v (not (contains? @originals v)))]
               (let [f @v
                     ;; an ann's :requires and :ensures, read as the spec reads a
                     ;; law: its names are the target's fns, then the spec's own
                     compile (fn [form]
                               (when form
                                 (let [q (qualify form (set (second form)) (set (keys (ns-publics (the-ns target))))
                                                  (set (keys (ns-interns (the-ns (:writ.spec/ns e))))) target (:writ.spec/ns e))]
                                   {:test (nth form 2)
                                    :f (let [g (eval-in (:writ.spec/ns e) q)]
                                         #(apply g %))})))
                     one (fn [[k sig]]
                           (let [c (get (:contracts e) k)]
                             (checked nm f sig tenv (arg-names v (count (:params sig)))
                                      {:requires (compile (:requires c))
                                       :ensures (compile (:ensures c))})))]
                 (wrap-var! v
                                     (if (contains? by-n nil)
                                       (one (get by-n nil))
                                       ;; an arity per ann, picked by the
                                       ;; argument count; an unsigned one runs
                                       ;; as it is
                                       (let [arities (update-vals by-n one)]
                                         (fn [& args]
                                           (apply (get arities (count args) f) args)))))
                 v))
             (for [[q sig] assumes
                   :let [v (assumed-var q)]
                   :when (and (var? v) (fn? @v) (not (contains? @originals v)))]
               (let [f @v]
                 (wrap-var! v (checked q f sig tenv (arg-names v (count (:params sig)))
                                       {:assumed true
                                        :requires (get-in e [:writ.spec/components q :requires])}))
                 v))
             (for [[v nm params test pred] recs
                   :when (not (contains? @originals v))]
               (let [f @v]
                 (wrap-var! v (recommended nm params test pred f))
                 v)))))))

(defn unwrap! [vars]
  (locking originals
    (doseq [v vars :when (contains? @originals v)]
      (wraps/forgotten! v)
      (alter-var-root v (constantly (get @originals v)))
      (swap! originals dissoc v))))

(defn instrument
  "Wrap every fn the spec signs with runtime checks and every helper with a
  recommendation. Undo with `unstrument`."
  ([spec-ns] (instrument spec-ns nil))
  ([spec-ns target]
   (let [e (entry spec-ns target)]
     (wrap! e)
     (:target e))))

(defn unstrument
  "Restore the fns `instrument` wrapped."
  ([spec-ns] (unstrument spec-ns nil))
  ([spec-ns target]
   (let [{:keys [target anns] :as e} (entry spec-ns target)]
     (unwrap! (concat
                (keep #(ns-resolve (the-ns target) %) (keys anns))
                (keep #(ns-resolve (the-ns (:writ.spec/ns e)) %) (keys (:recommends e)))))
     target)))

(defn unwritten?
  "Does target have no namespace loaded and no source to load it from?"
  [target]
  (and (symbol? target) (not (find-ns target)) (not (ns-resource target))))
