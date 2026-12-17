(ns writ.lean.clj-model.state
  "State variables as state passing: the atoms, refs and volatiles a behaviour spec declares
   with `vars` (writ.spec.vars), modelled as one map `st` of their values, keyed by each var's
   name as a keyword, passed into and out of the code that reads or updates them.

   A fn that touches a declared var (reads or updates it, or calls a fn that does, through the
   project's sources) is modelled from its source rewritten to a fn of one more argument, the
   state, that returns `[value st']`:

     (defn- take-cash [{:keys [amount] :as o}]          (fn take-cash [{:keys [amount] :as o} st]
       (swap! cash + amount)                      →       (let [[_ st1] (let [nv (+ (get st :cash) amount)]
       [:paid (assoc o :drawer @cash)])                                   [nv (assoc st :cash nv)])]
                                                            [[:paid (assoc o :drawer (get st1 :cash))] st1]))

   and a law's `(writ.spec.vars/with-vars [cash c0 …] body)`, which at run time sets the vars
   to the binders' values for body, is `body` over the state `{:cash c0 …}`; its
   `(writ.spec.vars/vars-now [cash …])` is the map of those vars' values at that point. The
   rewritten forms are plain Clojure the translator (writ.lean.clj-model.translate) models as it
   models any other; writ.lean.clj-model.laws gives the rewritten sources to the callees through
   `callees/*source-override*`.

   The rewrite is faithful to Jolt for what it accepts, and refuses (ex-data :kind
   :clj-model/state, a reason a kernel outcome shows) everything else:

   - evaluation order is kept: the arguments of a call, the items of a vector, the bindings of
     a `let` and the statements of a `do` are each bound in order, each over the state the one
     before left, so a read after an update sees it, and a pure form that throws still throws
     where it did; a map or set literal with more than one form that changes the state is
     refused (its order is unspecified);
   - `deref`/`@` of a var is its value in the state; `swap!` and `vswap!` (`alter` and
     `commute` of a ref inside `dosync`) apply the fn to it, `reset!`, `vreset!` (`ref-set`)
     set it, `swap-vals!`/`reset-vals!` give `[old new]`; each op is accepted only on the kind
     of reference it works on (`alter` outside `dosync` throws in Jolt, `swap!` on a ref
     throws), and only on references that are cells of their own: no validator (it may
     refuse an update), no watch (it runs code on every update), no two vars holding the
     same reference, no reference inside a var's value (independence-problems);
   - a fn literal outside any with-vars (a law's `(every? (fn [p] (with-vars [..] ..)) ..)`)
     is read with its body: no state is bound there, so its with-vars forms each set the
     vars, run and put them back, a pure value;
   - refused: a declared var used as a value (passed, returned, watched), an agent's `send`
     (its action runs later, on another thread), a fn literal inside a with-vars, `letfn`,
     `loop`, `try` or `locking` that touches the state (it runs when called, or rolls back), a touching fn used
     as a value or of several arities or a variadic one, `recur` in code that changes the
     state, and a `with-vars` inside another.

   A fn touches the state when its source names a declared var or a fn that touches it; the
   test reads every symbol of the source, so it may take a fn to touch that does not (it is
   then modelled with the state passed through unchanged), never the other way.

   Trusted for meaning, as the translator is (docs/trusted-base.md): a kernel-checked law over
   declared vars means what it says of the code only if this rewrite is what Jolt does, which
   writ.lean.clj-model-state-test checks by running the rewritten fns beside the real ones."
  (:require [writ.lower :as lower]))

(def with-vars-name "writ.spec.vars/with-vars")
(def vars-now-name "writ.spec.vars/vars-now")

(defn- refuse!
  [why form]
  (throw (ex-info (str "state: " why ": " (pr-str form))
                  {:kind :clj-model/state :why why :form form
                   :writ.lean.clj-model.laws/reason :unsupported-form})))

(defn- resolve-in [ns sym]
  (try (ns-resolve ns sym) (catch Throwable _ nil)))

(defn- vname [v] (when (var? v) (str (ns-name (:ns (meta v))) "/" (:name (meta v)))))

(defn- core-name [v]
  (when (and (var? v) (= "clojure.core" (str (ns-name (:ns (meta v)))))) (:name (meta v))))

;; ── The declared vars ───────────────────────────────────────────────────────────────────

(defn kind-of
  "The kind of reference var v holds: :atom, :ref, :volatile, :agent, or nil."
  [v]
  (let [x (when (and (var? v) (bound? v)) @v)]
    (cond (instance? clojure.lang.Atom x) :atom
          (instance? clojure.lang.Ref x) :ref
          (instance? clojure.lang.Volatile x) :volatile
          (instance? clojure.lang.Agent x) :agent)))

(defn- reference? [x]
  (or (instance? clojure.lang.Atom x) (instance? clojure.lang.Ref x)
      (instance? clojure.lang.Volatile x) (instance? clojure.lang.Agent x)))

(def ^:private search-limit
  "How many nodes of a var's value are searched for a reference inside it."
  1000000)

(defn- inner-reference
  "Why value x is not a plain value the state can hold, or nil: it holds a reference, or it is
   too large (or infinite) to search for one, which is not taken as holding none."
  [x]
  (let [nodes (take (inc search-limit) (rest (tree-seq coll? seq x)))]
    (cond (some reference? nodes) "its value holds a reference, a cell the state does not have"
          (< search-limit (count nodes)) (str "its value is too large to search for a reference inside it (over "
                                              search-limit " nodes)"))))

(defn independence-problems
  "[[var why] ...]: why each of the declared reference vars vs is not a cell of its own that
   only the ops on it change, as the state map takes it to be.  A validator may refuse an
   update; a watch runs code of its own on every update (it may set another var, or anything);
   two vars holding the identical reference are one cell, updated through either; a reference
   inside a var's value is a cell the map does not have.  Each makes the model of an update
   other than what Jolt does, so a var with any of them is refused."
  [vs]
  (let [cell? #(contains? #{:atom :ref} (kind-of %))]
    (concat
      (for [v vs :when (and (cell? v) (get-validator @v))]
        [v "it has a validator, which may refuse an update"])
      (for [v vs :when (and (cell? v) (seq (.getWatches @v)))]
        [v "it has a watch, which runs code of its own on every update"])
      (for [[i v] (map-indexed vector vs)
            u (take i vs)
            :when (and (kind-of v) (identical? @v @u))]
        [v (str "it holds the same reference as " (symbol u) ", so an update through either changes both")])
      (for [v vs :when (and (kind-of v) (not= :agent (kind-of v)))
            :let [why (inner-reference @@v)]
            :when why]
        [v why]))))

(defn var-key
  "The key of var v in the state: its name as a keyword."
  [v]
  (keyword (str (:name (meta v)))))

(def ^:private ops
  "clojure.core's reference ops: what each does, and the kinds of reference it works on."
  '{deref [:read #{:atom :ref :volatile :agent}]
    swap! [:swap #{:atom}], swap-vals! [:swap-vals #{:atom}]
    reset! [:reset #{:atom}], reset-vals! [:reset-vals #{:atom}]
    vswap! [:swap #{:volatile}], vreset! [:reset #{:volatile}]
    alter [:swap #{:ref}], commute [:swap #{:ref}], ref-set [:reset #{:ref}]
    send [:agent #{:agent}], send-off [:agent #{:agent}], send-via [:agent #{:agent}]})

;; ── Which fns touch the state ───────────────────────────────────────────────────────────

(defn- modelled-var? [v]
  (and (var? v) (not (re-find #"^(clojure|jolt)\." (str (ns-name (:ns (meta v))))))))

(defn- source-vars
  "The vars the symbols of source src ({:form :ns}) name in its namespace."
  [src]
  (let [n (the-ns (:ns src))]
    (set (keep #(when (symbol? %) (let [v (resolve-in n %)] (when (var? v) v)))
               (tree-seq coll? seq (:form src))))))

(defn touching
  "The fns among those reachable from vars `roots` through the sources `find-source` gives
   (a fn of a var to {:form (fn …) :ns} or nil) that touch the declared vars `vars` (a set of
   vars): a fn whose source names one, or names a fn that touches one."
  [vars find-source roots]
  (let [edges (loop [todo (vec roots) g {}]
                (if-let [v (peek todo)]
                  (let [todo (pop todo)]
                    (if (or (contains? g v) (not (modelled-var? v)) (contains? vars v))
                      (recur todo g)
                      (let [src (find-source v)
                            ws (if src (source-vars src) #{})]
                        (recur (into todo (remove #(contains? g %) ws)) (assoc g v ws)))))
                  g))]
    (loop [t (set (for [[v ws] edges :when (some vars ws)] v))]
      (let [t' (into t (for [[v ws] edges :when (some t ws)] v))]
        (if (= t t') t (recur t'))))))

;; ── The rewrite ─────────────────────────────────────────────────────────────────────────
;; ctx: {:ns ns :vars {var {:key k :kind kind}} :touches #{var} :counter atom :locals #{sym}
;;       :self sym :tx bool :log atom}. `tr` gives [:pure f], f a form of the value over the
;; state symbol s it was given, or [:st f], f a form of [value st'].

(defn- fresh [ctx base] (symbol (str base "__" (swap! (:counter ctx) inc))))

(defn- note! [ctx x] (when-let [l (:log ctx)] (swap! l conj x)))

(defn- branches
  "fs, fns of a ctx each translating one branch of a choice, called in order, each with a log
   of its own, noted in ctx's log as one [:alt [log ...]]: only one branch runs."
  [ctx fs]
  (if-let [l (:log ctx)]
    (let [rs (mapv (fn [f] (let [sub (atom [])] [(f (assoc ctx :log sub)) @sub])) fs)]
      (swap! l conj [:alt (mapv second rs)])
      (mapv first rs))
    (mapv #(% ctx) fs)))

(defn- lift
  "The [value st] form of result r over state s."
  [[kind f] s]
  (if (= :pure kind)
    (do (when (some #{'recur} (filter symbol? (tree-seq coll? seq f)))
          (refuse! "recur in code that changes the state" f))
        [f s])
    f))

(defn- plain? [f] (or (symbol? f) (keyword? f) (number? f) (string? f) (nil? f) (boolean? f) (char? f)))

(declare tr)

(defn- chain
  "Forms evaluated in order from state s; (k s' values) gives the result from the last state.
   A form that changes the state is bound, with the state it leaves, over the state the one
   before left; a pure form before such a form is bound to a local ahead of it, so it runs (and
   throws) where it did; a pure form after the last one is left in place, as it was written."
  [ctx s forms k]
  (let [steps (loop [fs (seq forms) s s acc []]
                (if-not fs
                  acc
                  (let [[kind g] (tr ctx s (first fs))]
                    (if (= :pure kind)
                      (recur (next fs) s (conj acc {:pure g}))
                      (let [x (fresh ctx "v") s2 (fresh ctx "st")]
                        (recur (next fs) s2 (conj acc {:st g :x x :s s2})))))))
        last-st (last (keep-indexed (fn [i m] (when (:st m) i)) steps))
        s' (if last-st (:s (nth steps last-st)) s)
        [binds vals] (reduce (fn [[binds vals] [i m]]
                               (cond (:st m) [(conj binds [(:x m) (:s m)] (:st m)) (conj vals (:x m))]
                                     (or (nil? last-st) (> i last-st) (plain? (:pure m))) [binds (conj vals (:pure m))]
                                     :else (let [x (fresh ctx "v")] [(conj binds x (:pure m)) (conj vals x)])))
                             [[] []] (map-indexed vector steps))
        [kind body] (k s' vals)]
    (cond (empty? binds) [kind body]
          last-st [:st (list 'clojure.core/let binds (lift [kind body] s'))]
          :else [kind (list 'clojure.core/let binds body)])))

(defn- mentions-state?
  "Does form f name a declared var or a fn that touches the state, outside ctx's locals?"
  [ctx f]
  (boolean (some (fn [x] (and (symbol? x) (not (contains? (:locals ctx) x))
                              (let [v (resolve-in (:ns ctx) x)]
                                (or (contains? (:vars ctx) v) (contains? (:touches ctx) v)
                                    (= with-vars-name (vname v)) (= vars-now-name (vname v))))))
                 (tree-seq coll? seq f))))

(defn- opaque
  "A form the rewrite does not enter: pure when it does not touch the state, else refused."
  [ctx f why]
  (if (mentions-state? ctx f) (refuse! why f) [:pure f]))

(defn- tr-do [ctx s forms]
  (if (empty? forms)
    [:pure nil]
    ;; a pure statement after the last that changes the state still runs, and may throw
    (chain ctx s (butlast forms)
           (fn [s' vals]
             (let [stmts (remove plain? vals)
                   [kind body] (tr ctx s' (last forms))]
               [kind (if (seq stmts)
                       (list 'clojure.core/let (vec (mapcat (fn [x] [(fresh ctx "_") x]) stmts)) body)
                       body)])))))

(defn- tr-let
  "A let (destructuring kept) in order: each init over the state the one before left."
  [ctx s bv body]
  (loop [ps (partition 2 bv) ctx ctx s s binds [] st? false]
    (if-let [[pat init] (first ps)]
      (let [[kind g] (tr ctx s init)
            ctx' (update ctx :locals into (lower/binding-names pat))]
        (if (= :pure kind)
          (recur (rest ps) ctx' s (conj binds pat g) st?)
          (let [s2 (fresh ctx "st")]
            (recur (rest ps) ctx' s2 (conj binds [pat s2] g) true))))
      (let [r (tr-do ctx s body)]
        (if (or st? (= :st (first r)))
          [:st (list 'clojure.core/let binds (lift r s))]
          [:pure (list 'clojure.core/let binds (second r))])))))

(defn- tr-if [ctx s [test then else :as args] form]
  (when-not (<= 2 (count args) 3) (refuse! "an if of other than two or three forms" form))
  (chain ctx s [test]
         (fn [s' [t]]
           (let [[a b] (branches ctx [#(tr % s' then) #(tr % s' else)])]
             (if (and (= :pure (first a)) (= :pure (first b)))
               [:pure (list 'if t (second a) (second b))]
               [:st (list 'if t (lift a s') (lift b s'))])))))

(defn- tr-case [ctx s [e & clauses]]
  (chain ctx s [e]
         (fn [s' [x]]
           (let [pairs (partition 2 clauses)
                 default (when (odd? (count clauses)) (last clauses))
                 all (branches ctx (cond-> (mapv (fn [[_ b]] #(tr % s' b)) pairs)
                                     (odd? (count clauses)) (conj #(tr % s' default))))
                 rs (subvec all 0 (count pairs))
                 rd (when (odd? (count clauses)) (peek all))
                 pure? (every? #(= :pure (first %)) all)
                 out (fn [r] (if pure? (second r) (lift r s')))]
             [(if pure? :pure :st)
              (apply list 'clojure.core/case x
                     (concat (mapcat (fn [[c _] r] [c (out r)]) pairs rs)
                             (when rd [(out rd)])))]))))

(defn- declared [ctx x]
  (when (and (symbol? x) (not (contains? (:locals ctx) x)))
    (let [v (resolve-in (:ns ctx) x)]
      (when-let [d (get (:vars ctx) v)] (assoc d :var v)))))

(defn- tr-op
  "A reference op `op` on declared var d."
  [ctx s [op allowed] d [_ _ & args] form]
  (let [k (:key d)]
    (when-not (contains? allowed (:kind d))
      (refuse! (str "this op does not work on " (name (:kind d)) " `" (:name (meta (:var d))) "`") form))
    (when (and (= :ref (:kind d)) (not= :read op) (not (:tx ctx)))
      (refuse! "a ref changed outside dosync, which throws" form))
    (case op
      :read (do (when (seq args) (refuse! "a deref with a timeout" form))
                (note! ctx [:read k])
                [:pure (list 'clojure.core/get s k)])
      :agent (refuse! "an agent's action runs later, on another thread, which writ does not model" form)
      (do (note! ctx [:update k form])
          (chain ctx s args
                 (fn [s' [f & xs :as vs]]
                   (let [nv (fresh ctx "new") old (fresh ctx "old")
                         st (list 'clojure.core/assoc s' k nv)]
                     [:st (case op
                            :swap (list 'clojure.core/let [nv (list* f (list 'clojure.core/get s' k) xs)] [nv st])
                            :swap-vals (list 'clojure.core/let [old (list 'clojure.core/get s' k)
                                                                nv (list* f old xs)]
                                             [[old nv] st])
                            :reset (do (when-not (= 1 (count vs)) (refuse! "a reset of other than one value" form))
                                       (list 'clojure.core/let [nv f] [nv st]))
                            :reset-vals (do (when-not (= 1 (count vs)) (refuse! "a reset of other than one value" form))
                                            (list 'clojure.core/let [old (list 'clojure.core/get s' k) nv f]
                                                  [[old nv] st])))])))))))

(defn- tr-with-vars [ctx s [_ bv & body :as form]]
  (when (:vars ctx) (refuse! "a with-vars inside another" form))
  (when-not (and (vector? bv) (even? (count bv))) (refuse! "with-vars takes [var value ...]" form))
  (let [pairs (partition 2 bv)
        vars (into {} (for [[x _] pairs
                            :let [v (resolve-in (:ns ctx) x)
                                  kind (kind-of v)]]
                        (do (when-not (and (var? v) kind) (refuse! "with-vars of something that is no reference var" x))
                            [v {:key (var-key v) :kind kind}])))
        _ (when-not (= (count vars) (count pairs)) (refuse! "a var given twice" form))
        ;; the state keys a var by its name: two of one name, in two namespaces, would be one
        _ (when-not (= (count vars) (count (set (map :key (vals vars)))))
            (refuse! "two vars of one name, which the state, keyed by name, cannot tell apart" form))
        _ (when-let [[v why] (first (independence-problems (map #(resolve-in (:ns ctx) (first %)) pairs)))]
            (refuse! (str "a var that is not a cell of its own: " why) (symbol v)))
        roots (set (keep #(when (symbol? %) (let [v (resolve-in (:ns ctx) %)] (when (var? v) v)))
                         (tree-seq coll? seq body)))
        ctx' (assoc ctx :vars vars :touches ((:touching ctx) (set (keys vars)) roots))]
    (chain ctx' s (map second pairs)
           (fn [_ xs]
             (let [st0 (fresh ctx "st")
                   init (into {} (map (fn [[x _] v] [(:key (get vars (resolve-in (:ns ctx) x))) v]) pairs xs))
                   r (tr-do (assoc ctx' :st-bound true) st0 body)]
               [:pure (list 'clojure.core/let [st0 init]
                            (if (= :pure (first r)) (second r) (list 'clojure.core/nth (second r) 0)))])))))

(defn- tr-vars-now [ctx s [_ vs :as form]]
  (when-not (:st-bound ctx) (refuse! "vars-now outside with-vars" form))
  (when-not (vector? vs) (refuse! "vars-now takes a vector of vars" form))
  [:pure (into {} (for [x vs :let [d (declared ctx x)]]
                    (do (when-not d (refuse! "vars-now of a var with-vars does not set" x))
                        [(:key d) (list 'clojure.core/get s (:key d))])))])

(defn- tr-call
  "A call: the head, then its arguments, in order; a fn that touches the state is given it."
  [ctx s [h & args :as form] v]
  (if (contains? (:touches ctx) v)
    (chain ctx s args (fn [s' xs] (note! ctx [:call v]) [:st (list* h (conj (vec xs) s'))]))
    (chain ctx s form (fn [_ xs] [:pure (apply list xs)]))))

(defn- tr-special
  "A special form h of form, else nil."
  [ctx s h args form]
  (case h
    quote [:pure form]
    if (tr-if ctx s args form)
    do (tr-do ctx s args)
    let* (tr-let ctx s (first args) (rest args))
    throw (chain ctx s args (fn [_ xs] [:pure (list* 'throw xs)]))
    var (if (declared ctx (first args)) (refuse! "a declared var used as a value" form) [:pure form])
    recur (chain ctx s args (fn [_ xs] [:pure (list* 'recur xs)]))
    (fn* letfn* loop* try case*) (opaque ctx form "a fn, loop or try that reads or updates the state")
    (opaque ctx form "a special form that touches the state")))

(defn- tr-fn
  "A fn literal outside any with-vars, (fn name? [params] body ..): no state is bound there,
  so its body touches the vars only through with-vars forms of its own, each of which sets
  them, runs and puts them back, a pure value (tr-with-vars).  Its body is read so; one that
  would change the state, or a fn of several arities, is refused."
  [ctx form]
  (let [more (rest form)
        nm (when (symbol? (first more)) (first more))
        [ps & body] (if nm (rest more) more)]
    (if-not (vector? ps)
      (opaque ctx form "a fn, loop, lazy or deferred form that reads or updates the state")
      (let [ctx' (update ctx :locals into (concat (lower/binding-names ps) (when nm [nm])))
            [kind b] (tr-do ctx' nil body)]
        (when-not (= :pure kind) (refuse! "a fn that changes the state" form))
        [:pure (apply list 'clojure.core/fn (concat (when nm [nm]) [ps b]))]))))

(defn- tr-core
  "A call of v, core name c, in form: the writ forms, an op on a declared var, the core
  macros read as such; nil for any other."
  [ctx s v c args form]
  (cond
    (= with-vars-name (vname v)) (tr-with-vars ctx s form)
    (and (= 'fn c) (not (:vars ctx))) (tr-fn ctx form)
    (= vars-now-name (vname v)) (tr-vars-now ctx s form)
    (and (get ops c) (declared ctx (first args))) (tr-op ctx s (get ops c) (declared ctx (first args)) form form)
    (= 'let c) (tr-let ctx s (first args) (rest args))
    (= 'case c) (tr-case ctx s args)
    (= 'dosync c) (tr-do (assoc ctx :tx true) s args)
    (#{'fn 'letfn 'loop 'locking 'lazy-seq 'delay 'future 'binding 'with-redefs} c)
    (opaque ctx form "a fn, loop, lazy or deferred form that reads or updates the state")))

(defn- tr-seq [ctx s form]
  (let [[h & args] form]
    (if (or (not (symbol? h)) (contains? (:locals ctx) h))
      (chain ctx s form (fn [_ xs] [:pure (apply list xs)]))
      (let [sp (special-symbol? h)
            v (when-not sp (resolve-in (:ns ctx) h))]
        (cond
          (= h (:self ctx)) (tr-call ctx s form (:self-var ctx))
          sp (tr-special ctx s h args form)
          :else
          (or (tr-core ctx s v (core-name v) args form)
              (if (and (var? v) (:macro (meta v)))
                (let [ex (binding [*ns* (:ns ctx)] (macroexpand-1 form))]
                  (if (identical? ex form) (opaque ctx form "a macro writ cannot expand") (tr ctx s ex)))
                (tr-call ctx s form v))))))))

(defn- tr-literal
  "A map or set literal: at most one item may change the state, for their order is
   unspecified."
  [ctx s form]
  (let [items (if (map? form) (mapcat identity form) (seq form))
        ;; read once to see which items change the state, under a log of its own: an item
        ;; chain reads again is noted then, not twice
        seen (atom [])
        rs (doall (map #(tr (assoc ctx :log seen) s %) items))]
    (when (< 1 (count (filter #(= :st (first %)) rs)))
      (refuse! "a map or set literal with more than one form that changes the state" form))
    (if (some #(= :st (first %)) rs)
      (chain ctx s items (fn [_ xs] [:pure (if (map? form) (apply list 'clojure.core/array-map xs)
                                                (apply list 'clojure.core/hash-set xs))]))
      [:pure (do (when-let [l (:log ctx)] (swap! l into @seen))
                 (if (map? form)
                   (into {} (map vec (partition 2 (map second rs))))
                   (set (map second rs))))])))

(defn- tr [ctx s form]
  (cond
    (symbol? form)
    (cond (contains? (:locals ctx) form) [:pure form]
          (declared ctx form) (refuse! "a declared var used as a value, not read with deref or updated" form)
          (contains? (:touches ctx) (resolve-in (:ns ctx) form))
          (refuse! "a fn that touches the state used as a value" form)
          :else [:pure form])
    (and (seq? form) (seq form)) (tr-seq ctx s form)
    (vector? form) (chain ctx s form (fn [_ xs] [:pure (vec xs)]))
    (or (map? form) (set? form)) (tr-literal ctx s form)
    :else [:pure form]))

;; ── Entry points ────────────────────────────────────────────────────────────────────────

(defn- base-ctx [ns touching-fn]
  {:ns (the-ns ns) :counter (atom 0) :locals #{} :touching touching-fn})

(defn touching-fn
  "The fn of (vars roots) giving the touching fns, over sources from find-source."
  [find-source]
  (fn [vars roots] (touching vars find-source roots)))

(defn rewrite-law-body
  "Law body `body`, read in namespace `ns`, with each `with-vars` in it as state passing, and
   the vars and touching fns it declares: {:form f :vars {var {:key :kind}} :touches #{var}}.
   A body with no with-vars is returned as it is."
  [body ns find-source]
  (if-not (some #(and (seq? %) (symbol? (first %))
                      (= with-vars-name (vname (resolve-in (the-ns ns) (first %)))))
                (tree-seq coll? seq body))
    {:form body}
    (let [log (atom [])
          seen (atom nil)
          tf (touching-fn find-source)
          ;; each with-vars of the body names its own roots: the touching fns are those of
          ;; every one of them, so a fn one calls is modelled however many follow it
          ctx (assoc (base-ctx ns (fn [vars roots]
                                    (let [t (tf vars roots)]
                                      (swap! seen (fn [[vs ts]] [(into (set vs) vars) (into (set ts) t)]))
                                      t)))
                     :log log)
          [_ f] (tr ctx nil body)
          [vars t] @seen]
      {:form f
       :vars (into {} (for [v vars] [v {:key (var-key v) :kind (kind-of v)}]))
       :touches t})))

(defn state-source
  "The state-passing source of fn var v, whose source is src ({:form (fn name? [params] body…)
   :ns}), under declared vars `vars` ({var {:key :kind}}) and touching fns `touches`:
   {:form (fn name [params… st] [value-form st']) :ns}, with :log, what it reads, updates and
   calls in order ([:read k] [:update k form] [:call var]), a choice of branches as one
   [:alt [log ...]], the log of each branch, of which one runs."
  [v src vars touches]
  (let [[_ & more :as form] (:form src)
        [nm more] (if (symbol? (first more)) [(first more) (rest more)] [nil more])]
    (when-not (vector? (first more))
      (refuse! "a fn that touches the state with several arities" form))
    (let [[params & body] more]
      (when (some #{'&} params) (refuse! "a variadic fn that touches the state" form))
      (let [log (atom [])
            nm (or nm (symbol (str (:name (meta v)))))
            ctx (assoc (base-ctx (:ns src) nil)
                       :vars vars :touches touches :log log :st-bound true
                       :locals (set (mapcat lower/binding-names params))
                       :self nm :self-var v)
            s0 (fresh ctx "st")
            r (tr-do ctx s0 body)]
        {:form (list 'fn nm (conj (vec params) s0) (lift r s0)) :ns (:ns src) :log @log}))))

(defn source-override
  "A callees source override modelling each fn of `touches` by its state-passing source,
   under declared vars `vars`, its plain source from find-source; other fns are nil (their
   own source). `variant` names it in the model records."
  [vars touches find-source]
  {:variant (str "state-" (mod (hash [(sort (map str (keys vars))) (sort (map str touches))]) 1000000007))
   :source (fn [v] (when (contains? touches v)
                     (when-let [src (find-source v)]
                       (dissoc (state-source v src vars touches) :log))))})
