(ns writ.lean.clj-model.callees
  "Calls from a modelled Clojure function to functions outside clojure.core. A call `(g x …)`
   of a var `g`:

   - a function whose source `*source-override*` or `*find-source*` gives, or a `defmodel`
     function (this namespace: a `defn` that records its source), is modelled from its source. The call goes to the arity Clojure picks for its argument
     count. The arities reachable from it form a call graph whose nodes are arities, not fns:
     a short arity that calls a long one is an ordinary call, and only arities that call each
     other both ways are a recursion. Each strongly connected group is translated once,
     callees first, into definitions named after the var: `clj.<ns>.<name>.a<n>` per arity
     (`.v<n>` for a variadic one). A recursive group shares one functional `….F`, entered
     through `CljM.fix<k>` with the default fuel of each entry's arguments
     (writ.lean.clj-model.translate). The env's :clj-model-vars extension records them per
     arity, keyed by the source, so later models reuse them and a changed source is
     translated again.
   - any other function outside `clojure.*` is refused (:no-source): a model rests on no
     assumption about code it does not read.

   Left out from Ansatz: the calls into DSL functions (`a/defn`, through the boundary's
   codecs) and the opaque axioms `clj.<ns>.<name>.opaque<n>` for a function with no source,
   with their compiled runtime. writ's laws are about Clojure code, which calls no DSL
   function, and an opaque axiom is an assumption a kernel-checked law must not rest on.
   Ansatz's `a/defmodel` macro in ansatz.core is replaced by `defmodel` here.

   Ported from Ansatz's src/ansatz/clj_model/callees.clj (Apache 2.0). See NOTICE."
  (:require [clojure.string :as str]
            [writ.lean.core :as a]
            [writ.lean.config :as config]
            [writ.lean.state :as state]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.source :as source]))

;; ── defmodel ────────────────────────────────────────────────────────────────────────────

(def ^{:doc "\"ns/name\" → {:form (fn name …) :ns ns-sym}: the sources of defmodel functions."}
  model-source-registry source/registry)

(defn register-source!
  "Record the source of the defmodel var `ns-sym/fname`: `fn-form` read in `ns-sym`, which
   stands while the var holds `value`, the fn it defines, when that is given."
  ([ns-sym fname fn-form] (source/register! ns-sym fname fn-form))
  ([ns-sym fname fn-form value] (source/register! ns-sym fname fn-form value)))

(defmacro defmodel
  "`defn` that also records the function's source for the model (Ansatz's a/defmodel): calls
   of it from a modelled function are modelled from this source. `^{:fuel form}` on the name
   sets the fuel of a recursive function, a form over its parameters (it stays off the var)."
  [fname & decl]
  (let [defn-form (list* 'defn fname decl)
        _ (source/defn-arities defn-form)
        fn-form (tr/defn->fn defn-form)]
    `(let [v# (defn ~(vary-meta fname dissoc :fuel) ~@decl)]
       (register-source! '~(ns-name *ns*) '~fname '~fn-form @v#)
       v#)))

(def ^:dynamic *find-constant*
  "nil, or a fn of a var giving {:value v} when it is a def of constant data (its source
   `(def name data)`, and the value loaded that data), else nil: writ.lean.clj-model.laws
   binds it. A use of such a var is modelled as the value (translate)."
  nil)

(defn constant-of
  "{:value v} of var `v` when it is a def of constant data (`*find-constant*`), else nil."
  [v]
  (when-let [f *find-constant*] (f v)))

(defn- qname [v] (str (ns-name (:ns (meta v))) "/" (:name (meta v))))

(def ^:dynamic *find-source*
  "nil, or a fn of a var not registered by `defmodel` giving its source {:form (fn …) :ns
   ns-sym}, or nil: a caller that models plain `defn`s (writ.lean.clj-model.laws, from the
   target's source file) binds it. It is asked at each use, so it answers from the file as it
   is now."
  nil)

(def ^:dynamic *source-override*
  "nil, or {:source f :variant s}: `f` a fn of a var giving the source {:form (fn …) :ns
   ns-sym} to model it by in place of its own, or nil (writ.lean.clj-model.laws binds it to
   guard a component's fns by their :requires). Consulted first and never registered, so it
   holds only while bound; `s` names it in the model records (`rec-key`)."
  nil)

(defn- rec-key
  "The key of var `v`'s model record in :clj-model-vars and :clj-model-vars-t: its name, and,
   while a source override is bound, the override's :variant, so a model built over overridden
   sources (a guarded component fn, or a caller of one) is kept apart from the plain one."
  [v]
  (let [vt (:variant *source-override*)]
    (cond-> (qname v) vt (str "#" vt))))

(defn- source-of
  "Var v's source: the override's, else the one *find-source* reads now (never a copy kept
   from an earlier read, which a changed file would make stale), else defmodel's, else the
   one the var carries as `::source` {:form (fn …) :ns ns-sym} (a fn writ defines as it
   runs, the model checker's obligation of a transition, writ.spec.model-states/define!)."
  [v]
  (or (when-let [o (:source *source-override*)] (o v))
      (when-let [find *find-source*] (find v))
      (source/registered-source v)
      (::source (meta v))))

(defn- mangle [s] (str/replace (str s) #"[^A-Za-z0-9_]" "_"))

(defn- base-of [v] (str "clj." (mangle (ns-name (:ns (meta v)))) "." (mangle (:name (meta v)))))

(defn- defined? [kname] (some? (env/lookup (a/env) (name/from-string kname))))

(defn- define-forms! [forms] (m/eval-forms! forms))

;; ── Arity nodes ─────────────────────────────────────────────────────────────────────────
;; The call graph's nodes are arities, [var i] (i the arity's index in its source): a call
;; `(g a …)` goes to the arity of g Clojure picks for that many arguments. So a short arity
;; that fills in defaults for a long one, `(defn clamp ([x] (clamp x 0 10)) ([x lo hi] …))`,
;; is an ordinary call of another definition, not a recursion; arities that call each other
;; both ways are one strongly connected group, a recursion.

(defn- arities-of
  "The parsed arities of modelled var `v` (translate/parse-fn), in source order."
  [v]
  (:arities (tr/parse-fn (:form (source-of v)))))

(defn- pick-index
  "The index of the arity of `as` Clojure picks for `n` arguments: the fixed arity of exactly n,
   else the variadic one n reaches; nil when none takes them."
  [as n]
  (or (first (keep-indexed (fn [i a] (when (and (nil? (:rest a)) (= n (count (:params a)))) i)) as))
      (first (keep-indexed (fn [i a] (when (and (:rest a) (<= (count (:params a)) n)) i)) as))))

(defn- sourced-var
  "The modelled var symbol `s` names in namespace `nsp`, or nil."
  [nsp s]
  (when (symbol? s)
    (let [x (try (ns-resolve nsp s) (catch Exception _ nil))]
      (when (and (var? x) (source-of x)) x))))

(defn- node-succ
  "The arity nodes node [v i]'s body calls (the call graph's edges, over-approximated): for a
   call `(g a …)` of a modelled var, the arity of g taking that many arguments; for any other
   mention of g (passed as a value, a local of its name), every arity of g. A call the scan
   does not see (a macro made it) is found by the translator, which models that arity then, or
   refuses it when it is being translated (ensure-node!)."
  [[v i]]
  (let [nsp (the-ns (:ns (source-of v)))
        out (volatile! #{})]
    (letfn [(walk [x]
              (cond
                (and (seq? x) (sourced-var nsp (first x)))
                (let [w (sourced-var nsp (first x))]
                  (when-let [j (pick-index (arities-of w) (count (rest x)))]
                    (vswap! out conj [w j]))
                  (run! walk (rest x)))
                (sourced-var nsp x)
                (let [w (sourced-var nsp x)]
                  (vswap! out into (map (fn [j] [w j]) (range (count (arities-of w))))))
                (map? x) (run! walk (mapcat identity x))
                (coll? x) (run! walk x)))]
      (walk (:body (nth (arities-of v) i))))
    @out))

(defn- sccs
  "The strongly connected groups of the graph reachable from `root` (Tarjan), callees first."
  [root succ]
  (let [index (atom {}) low (atom {}) stack (atom []) on (atom #{}) out (atom [])]
    (letfn [(visit [v]
              (let [i (count @index)]
                (swap! index assoc v i) (swap! low assoc v i)
                (swap! stack conj v) (swap! on conj v)
                (doseq [w (succ v)]
                  (cond (not (contains? @index w)) (do (visit w) (swap! low update v min (@low w)))
                        (@on w) (swap! low update v min (@index w))))
                (when (= (@low v) (@index v))
                  (let [[pre scc] (split-with #(not= v %) (rseq @stack))
                        scc (conj (vec pre) v)]
                    (reset! stack (vec (drop-last (count scc) @stack)))
                    (swap! on #(apply disj % scc))
                    (swap! out conj scc)))))]
      (visit root))
    @out))

(defn- constants-read
  "{qualified name value} of the constant vars (`constant-of`) var `v`'s source mentions: its
   model holds their values, so it is current only while they are."
  [v]
  (let [{:keys [form ns]} (source-of v)
        nsp (the-ns ns)]
    (into {} (comp (filter symbol?)
                   (keep #(try (ns-resolve nsp %) (catch Exception _ nil)))
                   (filter var?)
                   (keep #(when-let [c (constant-of %)] [(qname %) (:value c)])))
          (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) form))))

(defn- node-key
  "The key of arity node [v i]'s model record in :clj-model-vars and :clj-model-vars-t."
  [[v i]]
  [(rec-key v) i])

(defn- cached-node
  "The recorded model of arity node [v i], if it is of v's current source, the constants v
   reads have the values it was made with, and the arities it calls outside its group are
   modelled as they were (a callee whose source changed is modelled again, under another name)."
  [[v :as node]]
  (let [rec (get (env/get-extension @state/lean-env :clj-model-vars {}) (node-key node))]
    (when (and rec (= (:form rec) (:form (source-of v))) (= (:consts rec {}) (constants-read v))
               (every? (fn [[[q j] kname]]
                         (when-let [w (some-> q symbol find-var)] (= kname (:kname (cached-node [w j])))))
                       (:deps rec)))
      rec)))

(defn- deps-of
  "{[qualified name i] kname} of the arities outside `group` that node calls, as they are
   modelled now: its model calls their definitions by name."
  [node group]
  (into {} (for [[w j :as n] (node-succ node) :when (not (contains? group n))]
             [[(qname w) j] (:kname (cached-node n))])))

(defn- fresh-base
  "A name base for `v` not used by an earlier model (one a record names, or one any model was
   defined under, :clj-model-bases, as a record is replaced when its source changes and may
   change back) nor in `taken`."
  [v taken]
  (let [used (into (into (set (map :base (vals (env/get-extension @state/lean-env :clj-model-vars {}))))
                         (env/get-extension @state/lean-env :clj-model-bases #{}))
                   taken)
        b (base-of v)]
    (first (remove #(or (used %) (defined? (str % ".F"))) (cons b (map #(str b "_" %) (iterate inc 2)))))))

(defn- arity-name [base {:keys [params rest]}]
  (str base (if rest ".v" ".a") (count params)))

(defn- t-arity-name [base {:keys [params rest]}]
  (str base (if rest ".tv" ".t") (count params)))

(defn- entries
  "The arity nodes of one group as [{:node :var :ns :ar :fuel :base}], sorted; `base-of-node`
   names each node's definitions."
  [nodes base-of-node]
  (vec (for [[v i :as n] (sort-by (fn [[v i]] [(qname v) i]) nodes)
             :let [{:keys [form ns]} (source-of v)
                   {:keys [self arities]} (tr/parse-fn form)]]
         {:node n :var v :ns ns :ar (nth arities i) :fuel (:fuel (meta self)) :base (base-of-node n)})))

(defn- group-forms
  "The definitions of the group of arity entries `es`: per arity an entry; a recursive group
   (`recursive?`) through one shared functional `<base₀>.F`. `throw?`: the throw-mode twins
   (`<base₀>.TF`, entries `t-arity-name`, answering CljM.R)."
  [es recursive? throw?]
  (let [OV (if throw? 'CljM.R '(Option CljM.V))
        arity-name (if throw? t-arity-name arity-name)
        defn* (fn [kname binders body] (list 'writ.lean.core/defn (symbol kname) binders OV body))
        vbinders (fn [xs] (vec (mapcat (fn [x] [x :- 'CljM.V]) xs)))]
    (if-not recursive?
      (let [{:keys [node ns ar base]} (first es)
            ps (tr/all-params ar)
            {:keys [params body]} (tr/translate (list 'fn ps (:body ar)) ns nil
                                                (cond-> {:arity (count ps)} throw? (assoc :mode :throw)))]
        [(with-meta (defn* (arity-name base ar) (vbinders params) body) {:node node :arity ar})])
      (let [by-var (partition-by :var es)
            {:keys [members names]} (tr/index-members (map (fn [vs] {:name (:var (first vs)) :arities (mapv :ar vs)
                                                                     :ns (:ns (first vs)) :fuel (:fuel (first vs))})
                                                           by-var))
            F (str (:base (first es)) (if throw? ".TF" ".F"))
            lits (tr/int-weight (map :body members))]
        (tr/with-translation (:ns (first es))
          (fn []
            (let [{:keys [k binders body]} (tr/group-functional {} members {} names)]
              (cons (defn* F binders body)
                    (doall (for [vs by-var
                                 [e i] (map vector vs (get names (:var (first vs))))]
                             (let [mb (nth members i)
                                   xs (mapv tr/fresh (tr/all-params mb))
                                   fuel (or (tr/user-fuel {} mb xs) (tr/default-fuel xs lits))]
                               (with-meta (defn* (arity-name (:base e) mb) (vbinders xs) (tr/fix-entry (symbol F) k mb fuel xs throw?))
                                 {:node (:node e) :arity mb})))))))
          (when throw? :throw))))))

(defn- arity-record
  "The shape and name of definition `f` (group-forms'): {:clj-model/fixed n :clj-model/rest? r
   :kname k}."
  [f]
  (let [{:keys [params rest]} (:arity (meta f))]
    {:clj-model/fixed (count params) :clj-model/rest? (some? rest) :kname (str (second f))}))

(defn- define-group!
  "Translate and define the arity nodes `nodes` (one strongly connected group)."
  [nodes]
  (config/off-the-clock
   (fn []
     (let [group (set nodes)
           bases (reduce (fn [m v] (assoc m v (fresh-base v (set (vals m))))) {} (distinct (map first (sort-by (comp qname first) nodes))))
           es (entries nodes (fn [[v]] (bases v)))
           n0 (:node (first es))
           recursive? (or (< 1 (count nodes)) (contains? (node-succ n0) n0)
                          (tr/recursive? {:arities [(:ar (first es))]}))
           forms (doall (group-forms es recursive? false))]
       (define-forms! forms)
       (swap! state/lean-env env/update-extension :clj-model-bases #{} into (vals bases))
       (swap! state/lean-env env/update-extension :clj-model-vars {} merge
              (into {} (for [f forms :let [[v :as node] (:node (meta f))] :when node]
                         [(node-key node) (merge (arity-record f)
                                                 {:form (:form (source-of v)) :base (bases v) :recursive? recursive?
                                                  :consts (constants-read v) :deps (deps-of node group)})])))))))

(def ^:private ^:dynamic *translating*
  "The arity nodes whose groups are being translated ([:t node] for a throw-mode twin)."
  #{})

(defn- ensure-node!
  "The model of arity node [v i]: {:clj-model/fixed n :clj-model/rest? r :kname k …},
   translating (bottom-up) the groups it reaches that are not yet modelled. A call back into a
   group being translated that the source scan did not see (a macro made it) is refused."
  [node]
  (or (cached-node node)
      (do (when (*translating* node)
            (tr/refuse! :recursion (symbol (qname (first node))) "a recursive call the source does not show (made by a macro)"))
          (doseq [scc (sccs node node-succ) :when (not-every? cached-node scc)]
            (binding [*translating* (into *translating* scc)]
              (define-group! scc)))
          (cached-node node))))

;; ── Throw-mode twins ────────────────────────────────────────────────────────────────────
;; In throw mode (writ.lean.clj-model.translate) a call of a modelled arity goes to its twin
;; `<base>.t<n>` (`.tv<n>` variadic), its arity translated in throw mode: CljM.V → … →
;; CljM.R. A recursive group's twins share one functional `<base₀>.TF`, run by
;; `CljM.rfix<k>` (out of fuel is nc). A twin is made under its arity's model's base, so it
;; is current while that model is.

(defn- cached-twin [node]
  (when-let [r (cached-node node)]
    (let [t (get (env/get-extension @state/lean-env :clj-model-vars-t {}) (node-key node))]
      (when (= (:base t) (:base r)) t))))

(defn- define-twin-group!
  "Define the throw-mode twins of the arity nodes `nodes` (one strongly connected group, its
   models defined)."
  [nodes]
  (config/off-the-clock
   (fn []
     (let [es (entries nodes (fn [n] (:base (cached-node n))))
           forms (doall (group-forms es (:recursive? (cached-node (:node (first es)))) true))]
       (define-forms! forms)
       (swap! state/lean-env env/update-extension :clj-model-vars-t {} merge
              (into {} (for [f forms :let [node (:node (meta f))] :when node]
                         [(node-key node) (assoc (arity-record f) :base (:base (cached-node node)))])))))))

(defn- ensure-twin!
  "The throw-mode model of arity node [v i] (as ensure-node!'s), defined on first use."
  [node]
  (ensure-node! node)
  (or (cached-twin node)
      (do (when (*translating* [:t node])
            (tr/refuse! :recursion (symbol (qname (first node))) "a recursive call the source does not show (made by a macro)"))
          (doseq [scc (sccs node node-succ) :when (not-every? cached-twin scc)]
            (binding [*translating* (into *translating* (map #(vector :t %) scc))]
              (define-twin-group! scc)))
          (cached-twin node))))

(defn- source-call
  "The builder of a call of modelled var `v`: the arity Clojure picks for the arguments (its
   twin in throw mode), modelled on first use; no arity taking them is an arity error
   (`throws-term`)."
  [v]
  (let [as (arities-of v)]
    (fn [atoms]
      (if-let [i (pick-index as (count atoms))]
        (let [r (if (tr/throw-mode?) (ensure-twin! [v i]) (ensure-node! [v i]))]
          (list* (symbol (:kname r)) (tr/pack-args r atoms)))
        (tr/throws-term)))))

(defn inline-source
  "The source {:form (fn …) :ns ns-sym} of var `v` for inlining a call of it that passes a
   function (writ.lean.clj-model.translate), or nil."
  [v]
  (source-of v))

;; ── The hook ────────────────────────────────────────────────────────────────────────────

(defn call-var
  "The builder (argument atoms → model term) of a call of var `v` in a model (see the namespace
   doc); `form` is the call, for refusals."
  [v form]
  (cond
    (source-of v) (source-call v)
    (str/starts-with? (str (ns-name (:ns (meta v)))) "clojure.") (tr/refuse! :unmodelled-fn form)
    (not (fn? @v)) (tr/refuse! :unmodelled-form form)
    :else (tr/refuse! :no-source form)))
