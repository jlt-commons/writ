(ns writ.lean.clj-model.callees
  "Calls from a modelled Clojure function to functions outside clojure.core. A call `(g x …)`
   of a var `g`:

   - a `defmodel` function (this namespace: a `defn` that records its source) is modelled from
     its source. The defmodel functions reachable from `g` form a call graph; each strongly
     connected group is translated once, callees first, into definitions named after the var:
     `clj.<ns>.<name>.a<n>` per arity (`.v<n>` for a variadic one). A recursive group shares one
     functional `….F`, entered through `CljM.fix<k>` with the default fuel of each entry's
     arguments (writ.lean.clj-model.translate). The env's :clj-model-vars extension records
     them, keyed by the source, so later models reuse them and a changed source is translated
     again.
   - an `a/defn` of the DSL whose parameters and result are Nat, Int, Bool or String (their
     Jolt values are the Clojure values): `dec_T` each argument, then `some (enc_R (g y …))`. For
     a function defined by `define-modelled!` (writ.lean.clj-model.boundary) its model `g.clj`
     stands in for `g`.
   - any other function (outside `clojure.*`) is OPAQUE: the axiom
     `clj.<ns>.<name>.opaque<n> : CljM.V → … → Option CljM.V`. Its type is inhabited
     (`fun _ … => none`), so it cannot make the environment inconsistent; it assumes that `g`
     is a pure function of its arguments, and a model through it claims what Clojure returns
     whatever `g` returns. The env's :clj-model-opaque extension maps each axiom to its var;
     `opaque-in` lists those a declaration reaches, which `proof/trust-report` shows.

   Left out from Ansatz: the opaque axioms' compiled runtime (writ has no code generation), and
   Ansatz's `a/defmodel` macro in ansatz.core, replaced by `defmodel` here.

   Ported from Ansatz's src/ansatz/clj_model/callees.clj (Apache 2.0). See NOTICE."
  (:require [clojure.string :as str]
            [writ.lean.core :as a]
            [writ.lean.state :as state]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.surface.ingest :as ingest]))

;; ── defmodel ────────────────────────────────────────────────────────────────────────────

(defonce ^{:doc "\"ns/name\" → {:form (fn name …) :ns ns-sym}: the sources of defmodel functions."}
  model-source-registry (atom {}))

(defn register-source!
  "Record the source of the defmodel var `ns-sym/fname`: `fn-form` read in `ns-sym`."
  [ns-sym fname fn-form]
  (swap! model-source-registry assoc (str ns-sym "/" fname) {:form fn-form :ns ns-sym}))

(defmacro defmodel
  "`defn` that also records the function's source for the model (Ansatz's a/defmodel): calls
   of it from a modelled function are modelled from this source. `^{:fuel form}` on the name
   sets the fuel of a recursive function, a form over its parameters (it stays off the var)."
  [fname & decl]
  (let [fn-form (tr/defn->fn (list* 'defn fname decl))]
    `(do (register-source! '~(ns-name *ns*) '~fname '~fn-form)
         (defn ~(vary-meta fname dissoc :fuel) ~@decl))))

(defn- qname [v] (str (ns-name (:ns (meta v))) "/" (:name (meta v))))

(def ^:dynamic *find-source*
  "nil, or a fn of a var not registered by `defmodel` giving its source {:form (fn …) :ns
   ns-sym}, or nil: a caller that models plain `defn`s (writ.lean.clj-model.laws, from the
   target's source file) binds it. It is asked at each use, so it answers from the file as it
   is now."
  nil)

(def ^:dynamic *opaque?*
  "Whether a call of a function with no source becomes an opaque axiom (the default) or is
   refused (:no-source), for a caller that must rest on no axiom."
  true)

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
   from an earlier read, which a changed file would make stale), else defmodel's."
  [v]
  (or (when-let [o (:source *source-override*)] (o v))
      (when-let [find *find-source*] (find v))
      (get @model-source-registry (qname v))))

(defn- mangle [s] (str/replace (str s) #"[^A-Za-z0-9_]" "_"))

(defn- base-of [v] (str "clj." (mangle (ns-name (:ns (meta v)))) "." (mangle (:name (meta v)))))

(defn- defined? [kname] (some? (env/lookup (a/env) (name/from-string kname))))

(defn- define-forms! [forms] (m/eval-forms! forms))

;; ── defmodel callees ──────────────────────────────────────────────────────────────────

(defn- callees-of
  "The defmodel vars `v`'s source mentions (a call graph's edges; over-approximated)."
  [v]
  (let [{:keys [form ns]} (source-of v)
        ;; the fn's own name, `(fn name …)`, is no call: only a use in a body is
        form (if (and (seq? form) (symbol? (second form))) (cons (first form) (drop 2 form)) form)
        nsp (the-ns ns)]
    (into #{} (comp (filter symbol?)
                    (keep #(try (ns-resolve nsp %) (catch Exception _ nil)))
                    (filter #(and (var? %) (source-of %))))
          (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) form))))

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

(defn- cached
  "The recorded model of defmodel var `v`, if it is of its current source."
  [v]
  (let [{:keys [form]} (source-of v)
        rec (get (env/get-extension @state/lean-env :clj-model-vars {}) (rec-key v))]
    (when (= (:form rec) form) rec)))

(defn- fresh-base
  "A name base for `v` not used by an earlier version of its source."
  [v]
  (let [used (set (map :base (vals (env/get-extension @state/lean-env :clj-model-vars {}))))
        b (base-of v)]
    (first (remove #(or (used %) (defined? (str % ".F"))) (cons b (map #(str b "_" %) (iterate inc 2)))))))

(defn- arity-name [base {:keys [params rest]}]
  (str base (if rest ".v" ".a") (count params)))

(declare t-arity-name)

(defn- group-forms
  "The definitions of the defmodel group `fns` [{:var :form :ns :base}]: per arity an entry;
   a recursive group (`recursive?`) through one shared functional `<base₀>.F`. `throw?`: the
   recursive group's throw-mode twins (`<base₀>.TF`, entries `t-arity-name`, answering CljM.R)."
  [fns recursive? & [throw?]]
  (let [parsed (mapv (fn [{:keys [form] :as f}] (merge f (tr/parse-fn form))) fns)
        OV (if throw? 'CljM.R '(Option CljM.V))
        arity-name (if throw? t-arity-name arity-name)
        defn* (fn [kname binders body] (list 'writ.lean.core/defn (symbol kname) binders OV body))
        vbinders (fn [xs] (vec (mapcat (fn [x] [x :- 'CljM.V]) xs)))]
    (if-not recursive?
      (let [{:keys [var ns arities base]} (first parsed)]
        (for [ar arities]
          (let [{:keys [params body]} (tr/translate (list 'fn (tr/all-params ar) (:body ar)) ns nil {:arity (count (tr/all-params ar))})]
            (with-meta (defn* (arity-name base ar) (vbinders params) body) {:var var :arity ar}))))
      (let [{:keys [members names]} (tr/index-members (map (fn [{:keys [var arities ns self]}]
                                                             {:name var :arities arities :ns ns :fuel (:fuel (meta self))})
                                                           parsed))
            F (str (:base (first parsed)) (if throw? ".TF" ".F"))
            lits (tr/int-weight (map :body members))]
        (tr/with-translation (:ns (first parsed))
          (fn []
            (let [{:keys [k binders body]} (tr/group-functional {} members {} names)]
              (cons (defn* F binders body)
                    (doall (for [{:keys [var base]} parsed, i (get names var)]
                             (let [mb (nth members i)
                                   xs (mapv tr/fresh (tr/all-params mb))
                                   fuel (or (tr/user-fuel {} mb xs) (tr/default-fuel xs lits))]
                               (with-meta (defn* (arity-name base mb) (vbinders xs) (tr/fix-entry (symbol F) k mb fuel xs throw?))
                                 {:var var :arity mb})))))))
          (when throw? :throw))))))

(defn- define-group!
  "Translate and define the defmodel vars `vars` (one strongly connected group)."
  [vars]
  (let [fns (mapv (fn [v] (let [{:keys [form ns]} (source-of v)] {:var v :form form :ns ns :base (fresh-base v)}))
                  (sort-by qname vars))
        v0 (:var (first fns))
        recursive? (or (< 1 (count fns)) (contains? (callees-of v0) v0)
                       (tr/recursive? (tr/parse-fn (:form (first fns)))))
        forms (doall (group-forms fns recursive?))]
    (define-forms! forms)
    (swap! state/lean-env env/update-extension :clj-model-vars {} merge
           (into {} (for [{:keys [var form base]} fns]
                      [(rec-key var) {:form form :base base :recursive? recursive?
                                    :arities (vec (for [f forms :when (= var (:var (meta f)))
                                                        :let [{:keys [params rest]} (:arity (meta f))]]
                                                    {:clj-model/fixed (count params) :clj-model/rest? (some? rest)
                                                     :kname (str (second f))}))}])))))

(def ^:private ^:dynamic *translating*
  "The defmodel vars whose groups are being translated."
  #{})

(defn ensure-var-model!
  "The model of defmodel var `v`: {:arities [{:clj-model/fixed n :clj-model/rest? r :kname k} …]},
   translating (bottom-up) the groups it reaches that are not yet modelled. A call back into a
   group being translated that the source scan did not see (a macro made it) is refused."
  [v]
  (or (cached v)
      (do (when (*translating* v)
            (tr/refuse! :recursion (symbol (qname v)) "a recursive call the source does not show (made by a macro)"))
          (doseq [scc (sccs v callees-of) :when (not-every? cached scc)]
            (binding [*translating* (into *translating* scc)]
              (define-group! scc)))
          (cached v))))

(defn- arity-call
  "A call of a modelled function with arities `as` on `atoms`, as Clojure picks the arity; no
   arity taking them is an arity error (`throws-term`)."
  [as atoms]
  (let [n (count atoms)]
    (if-let [a (or (first (filter #(and (not (:clj-model/rest? %)) (= n (:clj-model/fixed %))) as))
                   (first (filter #(and (:clj-model/rest? %) (<= (:clj-model/fixed %) n)) as)))]
      (list* (symbol (:kname a)) (tr/pack-args a atoms))
      (tr/throws-term))))

;; ── Throw-mode twins ────────────────────────────────────────────────────────────────────
;; In throw mode (writ.lean.clj-model.translate) a call of a defmodel function goes to its
;; twin `<base>.t<n>` (`.tv<n>` variadic), its arity translated in throw mode: CljM.V → … →
;; CljM.R. A recursive group's twins share one functional `<base₀>.TF`, run by
;; `CljM.rfix<k>` (out of fuel is nc).

(defn- t-arity-name [base {:keys [params rest]}]
  (str base (if rest ".tv" ".t") (count params)))

(defn- twin-arities [forms var]
  (vec (for [f forms :when (or (nil? var) (= var (:var (meta f))))
             :let [{:keys [params rest]} (:arity (meta f))]]
         {:clj-model/fixed (count params) :clj-model/rest? (some? rest) :kname (str (second f))})))

(defn- ensure-group-twins!
  "The throw-mode twins of the recursive group of defmodel var `v`, defined and recorded for
   every var of the group; `v`'s record."
  [v]
  (let [scc (last (sccs v callees-of))
        fns (mapv (fn [w] (let [{:keys [form ns]} (source-of w)] {:var w :form form :ns ns :base (:base (cached w))}))
                  (sort-by qname scc))
        forms (doall (group-forms fns true true))]
    (define-forms! forms)
    (swap! state/lean-env env/update-extension :clj-model-vars-t {} merge
           (into {} (for [{:keys [var form]} fns]
                      [(rec-key var) {:form form :arities (twin-arities forms var)}])))
    (get (env/get-extension @state/lean-env :clj-model-vars-t {}) (rec-key v))))

(defn- ensure-twins!
  "The throw-mode arities of defmodel var `v` ({:arities [...]} as ensure-var-model!'s).
   Defined on first use, recorded in :clj-model-vars-t."
  [v]
  (let [{:keys [form base recursive?]} (ensure-var-model! v)]
    (let [rec (get (env/get-extension @state/lean-env :clj-model-vars-t {}) (rec-key v))]
        (cond
          (= form (:form rec)) rec
          ;; a record from before :recursive? was kept counts as recursive
          (not (false? recursive?)) (ensure-group-twins! v)
          :else
          (let [{:keys [ns]} (source-of v)
                {:keys [arities]} (tr/parse-fn form)
                forms (vec (for [ar arities]
                             (let [ps (tr/all-params ar)
                                   {:keys [params body]} (tr/translate (list 'fn ps (:body ar)) ns nil
                                                                       {:arity (count ps) :mode :throw})]
                               (with-meta (list 'writ.lean.core/defn (symbol (t-arity-name base ar))
                                                (vec (mapcat (fn [x] [x :- 'CljM.V]) params)) 'CljM.R body)
                                 {:arity ar}))))
                rec {:form form :arities (twin-arities forms nil)}]
            (define-forms! forms)
            (swap! state/lean-env env/update-extension :clj-model-vars-t {} assoc (rec-key v) rec)
            rec)))))

(defn- source-call
  "The builder of a call of defmodel var `v` with (Option-mode) arities `as`: in throw mode its
   twin."
  [v as]
  (fn [atoms]
    (if-not (tr/throw-mode?)
      (arity-call as atoms)
      (arity-call (:arities (ensure-twins! v)) atoms))))

;; ── DSL callees ─────────────────────────────────────────────────────────────────────────

(def scalar-types
  "The DSL types whose Jolt values are the Clojure values a plain Clojure caller passes."
  '#{Nat Int Bool String})

(defn- type-sym [t]
  (when (e/const? t)
    (let [s (symbol (name/->string (e/const-name t)))] (when (scalar-types s) s))))

(defn- kernel-name-of
  "The kernel name a DSL var holds (an `a/defn` Var holds its kernel name), or nil."
  [v]
  (let [x (try @v (catch Throwable _ nil))]
    (when (and (string? x) (defined? x)) x)))

(defn- dsl-signature
  "{:kname :params [T …] :ret R :model name?} for a var holding a DSL function over
   `scalar-types`, or nil."
  [v]
  (when-let [kname (kernel-name-of v)]
    (when-let [ci (env/lookup (a/env) (name/from-string kname))]
      (let [[ts r] (loop [t (:type ci) ts []]
                     (if (e/forall? t)
                       (recur (e/forall-body t) (conj ts (when (= :default (e/forall-info t)) (type-sym (e/forall-type t)))))
                       [ts (when-not (e/has-loose-bvars? t) (type-sym t))]))]
        (when (and r (every? some? ts))
          {:kname kname :params ts :ret r
           :model (some-> (get @@(requiring-resolve 'writ.lean.clj-model.boundary/registry) kname) :model-name)})))))

(defn- dsl-call
  "`(g a …)` for a DSL function: decode the arguments, call `g` (or its model), encode."
  [{:keys [kname params ret model]} atoms]
  (if (not= (count atoms) (count params))
    (m/none-of 'CljM.V)                       ;; a curried partial application or an arity error
    (let [codec @(requiring-resolve 'writ.lean.clj-model.boundary/codec)
          cs (mapv codec params) rc (codec ret)
          ys (mapv (fn [_] (tr/fresh "y")) params)
          inner (if model
                  (let [r (tr/fresh "r") z (tr/fresh "z")]
                    (list 'Option.bind (list* (symbol model) (map (fn [c y] (list (symbol (:enc c)) y)) cs ys))
                          (list 'fn [r :- 'CljM.V]
                                (list 'Option.bind (list (symbol (:dec rc)) r)
                                      (list 'fn [z :- ret] (list 'Option.some (list (symbol (:enc rc)) z)))))))
                  (list 'Option.some (list (symbol (:enc rc)) (list* (symbol kname) ys))))]
      (reduce (fn [body [a t c y]] (list 'Option.bind (list (symbol (:dec c)) a) (list 'fn [y :- t] body)))
              inner (reverse (map vector atoms params cs ys))))))

;; ── Opaque callees ──────────────────────────────────────────────────────────────────────

(defn- opaque!
  "The opaque axiom for `n`-argument calls of var `v` (declared on first use, through the kernel)."
  [v n]
  (let [kname (str (base-of v) ".opaque" n)]
    (when-not (defined? kname)
      (let [xs (mapv #(symbol (str "x" %)) (range n))
            pairs (ingest/parse-params (vec (mapcat (fn [x] [x :- 'CljM.V]) xs)))
            {ty :type-ansatz} (a/elab-signature (a/env) pairs '(Option CljM.V))]
        (swap! state/lean-env env/check-constant (env/mk-axiom (name/from-string kname) [] ty))
        (swap! state/lean-env env/update-extension :clj-model-opaque {} assoc kname (qname v))))
    kname))

(defn opaque-in
  "The functions (qualified names) whose opaque axioms the declaration `decl` reaches."
  ([decl] (opaque-in @state/lean-env decl))
  ([environment decl]
   (let [opaque (env/get-extension environment :clj-model-opaque {})]
     (vec (sort (distinct (keep #(get opaque (name/->string (:name %)))
                                (m/closure-constants environment [(str decl)]))))))))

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
    (source-of v) (let [{:keys [arities]} (ensure-var-model! v)] (source-call v arities))
    (dsl-signature v) (let [sig (dsl-signature v)]
                        ((requiring-resolve 'writ.lean.clj-model.boundary/install-codecs!))
                        (fn [atoms] (tr/lift-term (dsl-call sig atoms))))
    (str/starts-with? (str (ns-name (:ns (meta v)))) "clojure.") (tr/refuse! :unmodelled-fn form)
    (kernel-name-of v)
    (tr/refuse! :unmodelled-fn form "a DSL function whose parameters or result are not Nat, Int, Bool or String")
    (not (fn? @v)) (tr/refuse! :unmodelled-form form)
    (not *opaque?*) (tr/refuse! :no-source form)
    :else (fn [atoms] (tr/lift-term (list* (symbol (opaque! v (count atoms))) atoms)))))
