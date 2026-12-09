(ns writ.lean.clj-model.laws
  "A writ law as a goal about the Clojure model, proved by the model's default script and
   checked by writ's kernel.

   A law `(forall [x T …] body)` becomes a Clojure function of its bound variables,

     (fn [p…] (let [x <value of T built from p…> …]
                (if (and <refinement predicates>) (if body true (throw …)) true)))

   translated into the model (writ.lean.clj-model.translate) in the spec's namespace, so the
   target's fns and the spec's helpers it reaches are modelled from their source files
   (writ.lean.clj-model.callees, `*find-source*`; a fn with no source is refused, never an
   opaque axiom). It is defined with `boundary/define-modelled!` at result type Bool, and its
   conformance theorem

     law.conforms : ∀ p…, Option.isSome (Option.bind (law.clj (enc p)…) decBool) = true

   says that on every input the model answers `some true`: the law's body runs without
   throwing and is truthy (`=>`'s hypothesis false is true, as writ skips it). The model's
   default script proves it (boundary/prove-conforms!); every theorem goes through the kernel
   and its axioms are collected: a law is kernel-checked only when its theorems rest on no
   axiom beyond propext, Quot.sound and Classical.choice.

   Types. A writ type is expanded into the cases of how its values are represented at run
   time, each a set of typed kernel parameters and a Clojure form building the value from
   them; the law is one theorem per case (a cartesian product over the binders):
     Nat, Int          an Int (Nat: `Int.ofNat n`, so 0 ≤ x), any size: BigInts included
     Bool, String      themselves; Keyword, Symbol: a String, the full name
     (Vec T)           a vector of T (T one of Nat Int Bool String Keyword)
     (List T)          a vector, a list, a lazy seq, or nil (writ's generator draws all four)
     (Tuple A …)       a vector of its parts' cases
     (Opt T)           nil, or T's cases
     {:k T …}          a record (at most 8 keys: an array map in the order writ builds it,
                       sorted keys); an (Opt T) field is absent, nil or a T
     data (non-recursive)  `[:ctor field …]`, one case per constructor
     a refinement      its base's cases, its predicate a hypothesis
     (-> A … B)        a Lean function `A → … → B` (A…, B scalars: Nat Int Bool String
                       Keyword Symbol), every one of them, passed to the model by its codec
                       (boundary/fn-codec) as a model function: it decodes its arguments and
                       encodes the answer, no claim on an argument no decoder takes or on
                       another number of arguments. writ's generator (writ.spec.gen, GenFn)
                       draws pure fns, answering the same arguments the same way and never
                       throwing, whose answers on the domain form such a function, so every
                       fn it draws is covered. A result type with several representations (a
                       list: vector, seq or nil) would not be, and is refused, as is a fn
                       argument with no single decoding. A call passing the fn to one of the
                       target's fns inlines that fn (translate: a recursive one is refused);
                       a law over fns the script does not prove is tried again by induction
                       on its lists.
   Anything else (Any, Double, Map, Set, Index, a recursive data type, a list of compound
   values) is :unsupported-type.

   `(throws? e)` is first modelled as `(let [_ e] false)` (throws-free): where the model
   answers, e returns and `throws?` is false; where e throws the model makes no claim. That
   checks a law that says nothing throws. A law using throws? that the script does not prove
   so is tried again in throw mode (writ.lean.clj-model.throws): the law translated to a
   result `ret v | thr | nc`, `throws?` true of `thr`, and its model `R.toOpt` of that, so the
   conformance statement is the same (a law over a list the script does not prove is tried
   by induction on its lists). A law the throw-mode model cannot show, or that does not hold, is reported
   :throws.

   A graph's obligations and steps and a recursive call's termination obligations are
   ordinary laws over the state's and arguments' types, taken as any other.

   A component's `f:keeps-requires`, `(forall [x T …] (vector? [(f x …)]))`, means that each
   call f makes of a component's fn meets that fn's :requires: writ wraps the component's fns
   to throw where the :requires is false (writ.spec.instrument, `checked`). The route models
   that wrapping: while the law is translated each such fn's source is `(fn [x…] (if
   (requires x…) (f x…) (throw …)))` (callees/*source-override*, `guarded-source`), so its
   theorem, that f returns on every input, says every call meets the :requires. The guard is
   at every call, the component's calls of its own fns included (writ checks only calls from
   the code), so the claim is the stronger one. writ's wrapping also checks the component
   fns' argument and result types and :ensures; those are the component spec's laws and are
   not modelled here.

   Out of scope (reported :out-of-scope): a nested forall or exists, an exists law (a graph
   step that is taken, a guard some value passes), and a `:keeps-requires` law whose
   components' :requires cannot be read (out-of-scope-kind).

   Untrusted: this namespace, the translator and the script only produce theorems; the kernel
   checks them. What a checked theorem means for the Clojure code rests on the model and the
   translator being faithful to Jolt (tested by kernel evaluation, not proved)."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.callees :as callees]
            [writ.lean.clj-model.proof :as proof]
            [writ.lean.clj-model.translate :as tr]))

(def allowed-axioms
  "The axioms a kernel-checked law may rest on: Lean's standard three."
  #{"propext" "Quot.sound" "Classical.choice"})

(def reasons
  "Why a law is not kernel-checked."
  {:unsupported-type "a bound variable's type has no codec in the model"
   :unsupported-form "the translator refused a form the law reaches"
   :script-failed "the model's default script did not prove it"
   :budget "the proof ran out of its time budget"
   :out-of-scope "a kind of law the kernel route does not take yet"
   :axioms "its theorems rest on an axiom beyond propext, Quot.sound and Classical.choice"
   :throws "it uses throws?, and the script proved it neither throws-free nor in throw mode"
   :not-proved "writ only tested it, and the check asked for proved laws only"
   :not-attempted "writ neither proved nor tested it (it failed, is vacuous, or is closed or witnessed)"
   :error "the route failed unexpectedly"})

(defn- unsupported! [kind msg & [data]]
  (throw (ex-info msg (merge {::reason kind} data))))

;; ── Sources ─────────────────────────────────────────────────────────────────────────────

(def ^:private ns-forms
  "ns-sym → {name defn-form}: the top-level defns of a namespace's source file."
  (atom {}))

(defn- source-file [ns-sym]
  (let [base (-> (str ns-sym) (str/replace "-" "_") (str/replace "." "/"))]
    (some io/resource [(str base ".clj") (str base ".cljc")])))

(defn- read-ns-defns [ns-sym]
  (or (get @ns-forms ns-sym)
      (let [defns (if-let [url (source-file ns-sym)]
                    (binding [*ns* (the-ns ns-sym) *read-eval* false]
                      (let [r (java.io.PushbackReader. (io/reader url))
                            eof (Object.)]
                        (loop [acc {}]
                          (let [f (try (read {:eof eof :read-cond :allow} r) (catch Exception _ eof))]
                            (if (identical? f eof)
                              acc
                              (recur (if (and (seq? f) (#{'defn 'defn-} (first f)) (symbol? (second f)))
                                       (assoc acc (second f) f)
                                       acc)))))))
                    {})]
        (swap! ns-forms assoc ns-sym defns)
        defns)))

(def ^:private writ-own
  "writ's own namespaces, whose fns (`same`, `unique-by?`, …) are not modelled."
  #"writ\.(spec|spec\.[a-z.-]+|prove.*|lean\..*|kernel\..*|solve.*|norm|law|types|check.*|book|bundle.*|core|ann|data|kind|quant|proposition|measure|match)")

(defn find-source
  "The source {:form (fn …) :ns ns-sym} of a plain `defn` var, read from its namespace's file,
   or nil. writ's own namespaces are not modelled."
  [v]
  (let [nsym (ns-name (:ns (meta v)))]
    (when-not (re-matches writ-own (str nsym))
      (when-let [f (get (read-ns-defns nsym) (:name (meta v)))]
        {:form (tr/defn->fn f) :ns nsym}))))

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

(defn- requires-override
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

;; ── Types to cases ──────────────────────────────────────────────────────────────────────

(defn- plain [t]
  (cond (symbol? t) (symbol (name t))
        (seq? t) (apply list (map plain t))
        (map? t) (update-vals t plain)
        :else t))

(def ^:private scalar
  "writ type → [kernel type codec]."
  {'Nat ['Nat {:enc "CljM.encNat" :dec "CljM.decNat" :default 0}]
   'Int ['Int {:enc "CljM.encInt" :dec "CljM.decInt" :default 0}]
   'Bool ['Bool {:enc "CljM.encBool" :dec "CljM.decBool" :default false}]
   'String ['String {:enc "CljM.encString" :dec "CljM.decString" :default ""}]
   'Keyword ['String b/keyword-codec]
   'Symbol ['String b/symbol-codec]})

(def ^:private list-elements '#{Nat Int Bool String})

(def ^:private max-cases 32)

(defn- product
  "Combine the cases of parts: each combination's binders and hypotheses, and `f` of their
   forms."
  [case-lists f]
  (let [combos (reduce (fn [acc cs] (for [xs acc c cs] (conj xs c))) [[]] case-lists)]
    (when (> (count combos) max-cases)
      (unsupported! :unsupported-type (str "more than " max-cases " representations to cover")))
    (mapv (fn [cs] {:binders (vec (mapcat :binders cs))
                    :hyps (vec (mapcat :hyps cs))
                    :form (f (mapv :form cs))})
          combos)))

(defn- refinement-of [t tenv]
  (when (symbol? t) (get-in tenv [:writ.spec/refines (symbol (name t))])))

(def ^:dynamic *spec-ns*
  "The namespace the law is translated in (check-law binds it)."
  nil)

(defn- qualified-in
  "Form f with each symbol but `v` that names a var in namespace `nsym` as that var's full
   name, so it reads the same in another namespace."
  [f nsym v]
  (cond (and (symbol? f) (not= f v) (not (namespace f)))
        (let [x (try (ns-resolve (the-ns nsym) f) (catch Exception _ nil))]
          (if (var? x) (symbol (str (ns-name (:ns (meta x)))) (str (:name (meta x)))) f))
        (seq? f) (apply list (map #(qualified-in % nsym v) f))
        (vector? f) (mapv #(qualified-in % nsym v) f)
        (map? f) (into {} (map (fn [[k x]] [(qualified-in k nsym v) (qualified-in x nsym v)])) f)
        :else f))

(defn- refinement-pred
  "Refinement r's predicate as a form over its variable. A check's type environment holds
   the compiled predicate in :pred and its form in :pred-form (writ.spec.fit); a refinement
   of another spec reads its form in that spec's namespace."
  [r]
  (let [form (or (:pred-form r) (:pred r))]
    (when (fn? form)
      (unsupported! :unsupported-form "a refinement whose predicate has no form"))
    (if (and (:spec-ns r) *spec-ns* (not= (:spec-ns r) *spec-ns*))
      (qualified-in form (:spec-ns r) (:var r))
      form)))

(defn- data-of [t tenv]
  (let [h (if (seq? t) (first t) t)
        d (get tenv h)]
    (when (and d (map? d) (:ctors d) (not (:tvar d)))
      [d (if (seq? t) (vec (rest t)) [])])))

(defn- mentions? [t nm]
  (boolean (some #{nm} (tree-seq #(or (seq? %) (map? %) (vector? %)) #(if (map? %) (vals %) (seq %))
                                 (if (or (seq? t) (map? t) (vector? t)) t (list t))))))

(defn- subst [t m]
  (cond (symbol? t) (get m t t)
        (seq? t) (apply list (map #(subst % m) t))
        :else t))

(declare cases)

(defn- fresh [counter base]
  (symbol (str (str/replace (str base) #"[^A-Za-z0-9]" "_") "_" (swap! counter inc))))

(defn- list-cases [elem counter reps]
  (let [elem (plain elem)
        [kty] (get scalar elem)]
    (when-not (and kty (list-elements elem))
      (unsupported! :unsupported-type (str "a list of " (pr-str elem) " (lists of Nat, Int, Bool or String)")))
    (vec (for [rep reps]
           (if (= :nil rep)
             {:binders [] :hyps [] :form nil}
             (let [p (fresh counter "xs")]
               {:binders [[p (list 'List kty) (b/list-rep-codec rep kty)]] :hyps [] :form p}))))))

(defn cases
  "The cases of writ type `t`: [{:binders [[sym kernel-type codec] …] :hyps [form …] :form
   form}]. `tenv` is the spec's type environment (data types, :writ.spec/refines)."
  [t tenv counter]
  (let [t (if (symbol? t) (plain t) t)]
    (cond
      (refinement-of t tenv)
      (let [{v :var base :base :as r} (refinement-of t tenv)
            pred (refinement-pred r)]
        (mapv (fn [c] (update c :hyps conj (list 'clojure.core/let [v (:form c)] pred)))
              (cases base tenv counter)))

      (and (symbol? t) (scalar t))
      (let [[kty codec] (scalar t) p (fresh counter (str/lower-case (str t)))]
        [{:binders [[p kty codec]] :hyps [] :form p}])

      (and (seq? t) (= '-> (first t)))
      (let [ts (mapv plain (rest t))
            _ (when (or (< (count ts) 2) (not-every? #(and (symbol? %) (scalar %)) ts))
                (unsupported! :unsupported-type
                              (str "a fn of " (pr-str t) " (fns of Nat, Int, Bool, String, Keyword or Symbol"
                                   " arguments to one of them)")))
            [kts cs] [(mapv (comp first scalar) ts) (mapv (comp second scalar) ts)]
            codec (b/fn-codec (pop kts) (pop cs) (peek kts) (peek cs))
            p (fresh counter "f")]
        [{:binders [[p (reduce (fn [acc k] (list '=> k acc)) (peek kts) (rseq (pop kts))) codec]]
          :hyps [] :form p}])

      (and (seq? t) (= 'Vec (first t))) (list-cases (second t) counter [:vector])
      (and (seq? t) (= 'List (first t))) (list-cases (second t) counter [:vector :list :seq :nil])

      (and (seq? t) (= 'Tuple (first t)))
      (product (mapv #(cases % tenv counter) (rest t)) vec)

      (and (seq? t) (= 'Opt (first t)))
      (into [{:binders [] :hyps [] :form nil}] (cases (second t) tenv counter))

      (map? t)
      (let [ks (vec (sort-by str (keys t)))]
        (when (> (count ks) 8)
          (unsupported! :unsupported-type "a record of more than 8 fields (a hash map: its order is unknown)"))
        (product (mapv (fn [k] (let [ft (get t k)]
                                 (if (and (seq? ft) (= 'Opt (plain (first ft))))
                                   (into [{:binders [] :hyps [] :form ::absent}
                                          {:binders [] :hyps [] :form nil}]
                                         (cases (second ft) tenv counter))
                                   (cases ft tenv counter))))
                       ks)
                 (fn [vs] (apply array-map (mapcat (fn [k v] (when-not (= ::absent v) [k v])) ks vs)))))

      (data-of t tenv)
      (let [[d args] (data-of t tenv)
            h (if (seq? t) (first t) t)
            ctors (sort-by str (keys (:ctors d)))
            fields (fn [c] (mapv #(subst % (zipmap (:params d) args)) (:fields (get (:ctors d) c))))]
        (when (some (fn [c] (some #(mentions? % h) (fields c))) ctors)
          (unsupported! :unsupported-type (str "the recursive data type " h)))
        (vec (mapcat (fn [c] (product (mapv #(cases % tenv counter) (fields c))
                                      (fn [vs] (into [(keyword (name c))] vs))))
                     ctors)))

      :else (unsupported! :unsupported-type (str "the type " (pr-str t))))))

;; ── The law as a function ───────────────────────────────────────────────────────────────

(defn- head? [f s] (and (seq? f) (symbol? (first f)) (= s (name (first f)))))

(defn- leading-foralls [p]
  (loop [p p bs []]
    (if (head? p "forall")
      (let [[_ bv body] p] (recur body (into bs (partition 2 bv))))
      [bs p])))

(defn- check-scope! [body]
  (doseq [f (tree-seq coll? seq body)]
    (cond (head? f "forall") (unsupported! :out-of-scope "a nested forall")
          (head? f "exists") (unsupported! :out-of-scope "an exists"))))

(defn- throws-free
  "Form f with each `(throws? e)` in it as `(let [_ e] false)`.

   writ's `throws?` is true when evaluating e (realising every lazy seq in its value) throws
   anything but a writ error, false when it returns. The model answers `some v` for e only
   when Jolt returns a value whose EDN is v, so fully realised; so where the model answers
   for `(let [_ e] false)` it answers `some false`, which is `throws?`'s value there. Where e
   throws, or the model makes no claim, it answers `none`, and so does the law: the model
   cannot tell a throw from no claim. A law is checked only when its model answers `some
   true` on every input, so a law that says something throws on some input is never
   checked; one that says nothing throws can be."
  [f]
  (cond (and (head? f "throws?") (= 2 (count f))) (list 'clojure.core/let ['_ (throws-free (second f))] false)
        (seq? f) (apply list (map throws-free f))
        (vector? f) (mapv throws-free f)
        (map? f) (into {} (map (fn [[k v]] [(throws-free k) (throws-free v)])) f)
        (set? f) (set (map throws-free f))
        :else f))

(defn- says-throws? [prop]
  (boolean (some #(head? % "throws?") (tree-seq coll? seq prop))))

(defn- body-form
  "The law's body as a Clojure expression whose truthiness is the law's: an implication's
   hypothesis false is true (writ skips the case)."
  [p]
  (cond (head? p "=>") (list 'if (body-form (nth p 1)) (body-form (nth p 2)) true)
        (and (head? p "and") (= 'and (first p))) (cons 'clojure.core/and (map body-form (rest p)))
        :else p))

(defn law-fn
  "The law `prop` (qualified, leading foralls) as [{:params [sym :- T …] :codecs [...] :fn (fn
   …)} …], one per case of its binders' representations. `throw-mode?`: `throws?` is kept,
   for the throw-mode translation (writ.lean.clj-model.throws), not made throws-free."
  [prop tenv & [throw-mode?]]
  (let [[bs body] (leading-foralls prop)
        _ (check-scope! body)
        counter (atom 0)
        per-binder (mapv (fn [[_ t]] (cases t tenv counter)) bs)
        combos (reduce (fn [acc cs] (for [xs acc c cs] (conj xs c))) [[]] per-binder)
        _ (when (> (count combos) max-cases)
            (unsupported! :unsupported-type (str "more than " max-cases " representations to cover")))]
    (for [cs combos
          :let [binders (vec (mapcat :binders cs))
                hyps (vec (mapcat :hyps cs))
                lets (vec (mapcat (fn [[x _] c] [x (:form c)]) bs cs))
                checked (list 'if (body-form (if throw-mode? body (throws-free body))) true
                              '(throw (ex-info "the law does not hold" {})))
                guarded (if (seq hyps) (list 'if (cons 'clojure.core/and hyps) checked true) checked)]]
      {:params (vec (mapcat (fn [[p t _]] [p :- t]) binders))
       :codecs (mapv #(nth % 2) binders)
       :fn (list 'fn (mapv first binders) (if (seq lets) (list 'clojure.core/let lets guarded) guarded))})))

;; ── Proving ─────────────────────────────────────────────────────────────────────────────

(defonce ^:private counter (atom 0))

(defn- kname [spec-ns law i]
  (let [m #(str/replace (str %) #"[^A-Za-z0-9]" "_")]
    (str "law." (m spec-ns) "." (m law) "." i "_" (swap! counter inc))))

(defn- outcome [kind detail] {:kernel :not-checked :reason kind :detail detail})

(defn- classify
  "The outcome of a failure `t` of the route."
  [t over?]
  (let [d (ex-data t)]
    (cond (::reason d) (outcome (::reason d) (ex-message t))
          (or over? (= :writ.lean/budget (:kind d))) (outcome :budget (ex-message t))
          (= :clj/refused (:kind d)) (outcome :unsupported-form (str (name (:reason d)) ": " (pr-str (:form d))))
          (= :clj-model/no-codec (:kind d)) (outcome :unsupported-type (ex-message t))
          ;; the meta layer and tactics fail with ex-info; anything else (a missing
          ;; namespace, a host error) is not the script's failure
          (not (instance? clojure.lang.ExceptionInfo t)) (outcome :error (or (ex-message t) (str t)))
          :else (outcome :script-failed (first (str/split-lines (or (ex-message t) (str t))))))))

(defn- prove-case!
  "Prove the conformance of law model `n` by the model's script; in throw mode, or over a fn
   binder, a law over a list the script does not prove is tried again by induction on its
   lists (proof/throw-induction-script: a throw inside a callback, or what an unknown fn
   answers, depends on the elements in order)."
  [n mode]
  (try (b/prove-conforms! n [])
       (catch Throwable t
         (let [{:keys [pairs codecs]} (b/info n)
               pairs (mapv (fn [[p ty]] [p ty]) pairs)]
           (if (and (or (= :throw mode) (some :fn-arity codecs))
                    (some (fn [[_ ty]] (= 'List (if (seq? ty) (first ty) ty))) pairs))
             (try (b/prove-conforms! n (proof/throw-induction-script n pairs))
                  (catch Throwable _ (throw t)))
             (throw t))))))

(defn- prove-cases
  "Define and prove the law's model for each case `fns` (law-fn's), in `mode` (nil or :throw);
   the checked outcome, or an :axioms one. Throws when a case fails."
  [spec-ns law-name fns mode]
  (loop [[f & more] fns i 0 thms []]
    (if-not f
      (let [axioms (vec (sort (distinct (mapcat #(a/collect-axioms (:name %)) thms))))
            bad (remove allowed-axioms axioms)]
        (if (seq bad)
          (outcome :axioms (str/join ", " bad))
          (cond-> {:kernel :checked :theorems thms :axioms axioms} mode (assoc :mode mode))))
      (let [n (kname spec-ns law-name i)]
        (b/define-modelled! n (:params f) 'Bool (:fn f) spec-ns (cond-> {:codecs (:codecs f)} mode (assoc :mode mode)))
        (prove-case! n mode)
        (recur more (inc i) (conj thms {:name (str n ".conforms") :model (str n ".clj")
                                        :codecs (mapv :enc (:codecs f))}))))))

(defn check-law
  "Try to kernel-check law `law-name` of `spec-ns`, its proposition `prop` qualified, under the
   spec's type environment `tenv`, in the current session (the model and codecs installed).
   `budget-ms` bounds the whole attempt. A law that uses `throws?` and whose throws-free
   model the script does not prove is tried again in throw mode (writ.lean.clj-model.throws:
   its model is `R.toOpt` of a result that tells a throw from no claim, so the conformance
   statement is the same). Returns {:kernel :checked :theorems [{:name :model :codecs [enc
   …]}] :axioms […] :ms n} (:mode :throw when proved in throw mode) or {:kernel :not-checked
   :reason k :detail s :ms n}."
  [spec-ns law-name prop tenv {:keys [budget-ms] :or {budget-ms 60000} :as opts}]
  (let [t0 (System/nanoTime)
        deadline (+ t0 (* 1000000 (long budget-ms)))
        ms #(quot (- (System/nanoTime) t0) 1000000)
        over? #(> (System/nanoTime) deadline)]
    (assoc
     (binding [*spec-ns* spec-ns
               callees/*find-source* find-source
               callees/*opaque?* false
               callees/*source-override* (some-> (::guards opts) requires-override)
               config/*deadline* deadline
               a/*verbose* false]
       (try
         (prove-cases spec-ns law-name (vec (law-fn prop tenv)) nil)
         (catch Throwable t
           (let [o (classify t (over?))]
             (if-not (and (= :script-failed (:reason o)) (says-throws? prop))
               o
               (try
                 (prove-cases spec-ns law-name (vec (law-fn prop tenv true)) :throw)
                 (catch Throwable t2
                   (let [o2 (classify t2 (over?))]
                     (if (#{:script-failed :unsupported-form} (:reason o2))
                       (outcome :throws (str "it uses throws?, and the script proved it neither"
                                             " throws-free nor in throw mode (a throw where the"
                                             " model makes no claim: a lazy seq not realised in"
                                             " full, a hash-ordered collection, out of fuel); "
                                             (:detail o2)))
                       o2)))))))))
     :ms (ms))))

;; ── The session ─────────────────────────────────────────────────────────────────────────

(defonce ^:private base-env (atom nil))

(defn ensure-session!
  "Make the current env writ's Init with the model and codecs installed, once per process
   (admitting Init takes about a minute); later calls keep the env the earlier laws grew."
  []
  (locking base-env
    (when-not (and @state/lean-env (env/lookup @state/lean-env (name/from-string "CljM.decSym")))
      (if-let [e @base-env]
        (a/init! e)
        (do (a/init!)
            (binding [a/*verbose* false]
              (m/install-model!)
              (b/install-codecs!))
            (reset! base-env @state/lean-env))))
    :ready))

;; ── A check's laws ──────────────────────────────────────────────────────────────────────

(defn- keeps-requires?
  "Is result r a component's `f:keeps-requires` law?"
  [r]
  (boolean (and (:guard-law r) (not (:graph r)) (not (:step-of r)) (not (:termination r)))))

(defn- components-of
  "The components spec `spec-ns` builds on (writ.spec.instrument/entry's
   :writ.spec/components), or nil when it is no spec."
  [spec-ns]
  (try (:writ.spec/components ((requiring-resolve 'writ.spec.instrument/entry) spec-ns nil))
       (catch Throwable _ nil)))

(defn- requires-guards
  "{qualified-fn requires-form} of the components whose fns have a :requires."
  [components]
  (into {} (keep (fn [[q c]] (when-let [f (get-in c [:requires :form])] [q f]))) components))

(defn- out-of-scope-kind
  "Why a law of writ's check is not one this route takes, or nil.

   A graph's obligations (an edge lands in its targets, its frame, its model, a refused
   step, two cases that never hold at once), a step's law and a recursive call's
   termination obligation are each an ordinary law over the state's and the arguments'
   types, `(forall [s State a Arg …] body)`, and are taken as any other; a law with a
   hypothesis witness is taken for its proposition (the witness, that the hypothesis can
   hold, stays writ's). A step that is taken, or a guard that some value passes, is an
   `exists`, which the route does not take (check-scope!). A component's
   `f:keeps-requires` says only that f returns; what it means, that each call meets the
   component's :requires, rests on writ wrapping those calls to throw. It is taken with the
   component's fns modelled so (check-law's ::guards, `guarded-source`), which needs the
   spec's components (opts :writ.spec/components, else read from the spec); without them it
   is not."
  [r guards]
  (cond (nil? (:prop r)) "a law with no proposition"
        (and (keeps-requires? r) (empty? guards))
        (str "a component's :requires kept at each call: writ checks it by wrapping the"
             " component's fns to throw, and no component :requires was given to model that")))

(defn- kernel-entry
  "A law's :kernel entry from check-law's outcome."
  [o]
  (if (= :checked (:kernel o))
    {:status :kernel-checked :theorems (count (:theorems o)) :axioms (:axioms o) :ms (:ms o)}
    (cond-> {:status :not-checked :reason (:reason o)}
      (:detail o) (assoc :detail (:detail o))
      (:ms o) (assoc :ms (:ms o)))))

(def ^:private attempted
  "writ's statuses of the laws each :attempt takes to the kernel."
  {:proved #{:proved}
   :tested #{:proved :tested :unproved}})

(defn- attempt-set [opts]
  (case (:attempt opts :tested)
    :proved (attempted :proved)
    (:tested :all) (attempted :tested)
    (throw (ex-info (str "the kernel's :attempt is :tested (the default) or :proved, had: "
                         (pr-str (:attempt opts)))
                    {:writ/error true}))))

(defn- skipped
  "Why a law of status s is not attempted, under the statuses taken."
  [s taken]
  (if (and (#{:tested :unproved} s) (not (taken s)))
    {:kernel :not-checked :reason :not-proved}
    {:kernel :not-checked :reason :not-attempted :detail (str "writ's status is " (name s))}))

(defn- check-laws*
  "check-laws, in the session."
  [spec-ns results tenv opts]
  (ensure-session!)
  (forget-sources!)
  (let [taken (attempt-set opts)
        guards (requires-guards (if (contains? opts :writ.spec/components)
                                  (:writ.spec/components opts)
                                  (when (some keeps-requires? results) (components-of spec-ns))))
        outcomes (mapv (fn [r]
                         (cond (:lemma r) nil
                               (out-of-scope-kind r guards) {:kernel :not-checked :reason :out-of-scope
                                                             :detail (out-of-scope-kind r guards)}
                               (not (taken (:status r))) (skipped (:status r) taken)
                               :else (check-law spec-ns (:law r) (:prop r) tenv
                                                (cond-> opts (keeps-requires? r) (assoc ::guards guards)))))
                       results)
        checked (keep-indexed (fn [i o] (when (= :checked (:kernel o))
                                          {:law (:law (nth results i)) :theorems (:theorems o)}))
                              outcomes)
        export (when (seq checked)
                 ((requiring-resolve 'writ.lean.export/export)
                  @state/lean-env @@(requiring-resolve 'writ.kernel.init-env/env)
                  (mapcat #(map :name (:theorems %)) checked)))]
    {:results (mapv (fn [r o] (cond-> r o (assoc :kernel (kernel-entry o)))) results outcomes)
     :evidence (when export {:export export :laws (vec checked)})}))

(defn check-laws
  "writ's law results of spec `spec-ns` (each with its qualified :prop and :status), each
   but a lemma given a :kernel entry: {:status :kernel-checked …} or {:status :not-checked
   :reason k :detail s}. The laws writ proved and the ones it only tested are attempted (a
   failed, vacuous, closed or witnessed one is :not-attempted); opts :attempt :proved
   attempts only the proved ones (:not-proved for the rest). A tested law the kernel checks
   keeps writ's :status: the kernel's verdict is its :kernel entry alone. opts: :budget-ms
   per law (default 60000). Returns {:results … :evidence {:export s :laws […]}} (:evidence
   nil when no law was checked). Runs in this process's writ.lean session: the first call
   admits Init (about a minute)."
  [spec-ns results tenv opts]
  ;; one check at a time: the session is this process's writ.lean environment
  (locking base-env
    (check-laws* spec-ns results tenv opts)))

(defn coverage
  "The report's kernel summary of results: how many laws were kernel-checked, how many of
   those writ only tested (:tested-checked), and the others by reason."
  [results]
  (let [ks (keep :kernel results)
        checked? #(= :kernel-checked (get-in % [:kernel :status]))]
    {:checked (count (filter #(= :kernel-checked (:status %)) ks))
     :tested-checked (count (filter #(and (checked? %) (not= :proved (:status %))) results))
     :laws (count ks)
     :not-checked (into (sorted-map) (frequencies (keep :reason ks)))}))
