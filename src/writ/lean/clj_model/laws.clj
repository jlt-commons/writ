(ns writ.lean.clj-model.laws
  "A writ law as a goal about the Clojure model, proved by the model's default script and
   checked by writ's kernel.

   A law `(forall [x T …] body)` becomes a Clojure function of its bound variables,

     (fn [p…] (let [x <value of T built from p…> …]
                (if (and <refinement predicates>) (if body true (throw …)) true)))

   translated into the model (writ.lean.clj-model.translate) in the spec's namespace, so the
   target's fns and the spec's helpers it reaches are modelled from their source files
   (writ.lean.clj-model.callees, `*find-source*`; a fn with no source is refused, never an
   opaque axiom). A closed multimethod is read as the one defn writ.multi makes of it, while
   its methods are the ones its source defines; a defrecord as its constructors ->R and map->R
   over the model's record (`record-defns`). A var defined as data, `(def rates {:a 1})`, is that data
   (`find-constant`), when its value loaded is the data its source gives; one computed by code,
   `(def nodes (set (range n)))`, is the data it loaded while its source, evaluated again,
   gives that value. A law of a
   behaviour spec that declares `vars` sets them with `with-vars` and reads them with
   `vars-now`; its body is rewritten (writ.lean.clj-model.state) so the atoms, refs and
   volatiles it and the fns it calls read and update are a map passed along in order, each
   such fn modelled from its rewritten source, and anything that rewrite cannot model is
   refused. It is defined with `boundary/define-modelled!` at result type Bool, and its
   conformance theorem

     law.conforms : ∀ p…, Option.isSome (Option.bind (law.clj (enc p)…) decBool) = true

   says that on every input the model answers `some true`: the law's body runs without
   throwing and is truthy (`=>`'s hypothesis false is true, as writ skips it). The model's
   default script proves it (boundary/prove-conforms!), or, over a few Bool parameters alone
   (finite values), the kernel's reduction at each of their values
   (boundary/check-finite-conforms!); every theorem goes through the kernel
   and its axioms are collected: a law is kernel-checked only when its theorems rest on no
   axiom beyond propext, Quot.sound and Classical.choice.

   Types. A writ type is expanded into the cases of how its values are represented at run
   time, each a set of typed kernel parameters and a Clojure form building the value from
   them; the law is one theorem per case (a cartesian product over the binders):
     Nat, Int          an Int (Nat: `Int.ofNat n`, so 0 ≤ x), any size: BigInts included
     Bool, String      themselves; Keyword, Symbol: a String, the full name
     Double, Float     a Float (NaN, the infinities and -0.0 included)
     (Vec T)           a vector of T
     (List T)          a vector, a list, a lazy seq, or nil (writ's generator draws all four)
     (Tuple A …)       a vector of its parts' cases
     a literal         itself, no parameter
     (Or l1 … lk)      literals: k-1 Bool parameters c…, the value `(if c1 l1 (if c2 l2 … lk))`,
                       each literal for some choice and no other value
     (Or A …)          of other types: the cases of each
     (Opt T)           nil, or T's cases
     {:k T …}          a record (at most 8 keys: an array map in the order writ builds it,
                       sorted keys); an (Opt T) field is absent, nil or a T
     data (non-recursive)  `[:ctor field …]`, one case per constructor
     a refinement      its base's cases, its predicate a hypothesis
     a record type     (writ.spec/record-type R …: a refinement built by map->R) `(map->R m)`
                       for each case m of its base; a record of R's class in the model
                       (CljM.V.vrec), which `=` tells from a map, as Jolt does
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
     (Map K T), K literals  each key absent or one of T's cases, the map `(into {} (hash-set
                       [k v] …))`, whose order the model does not claim (colls: vumap)
   A value inside a collection, and a type whose values one case cannot spell (a Map, a Set,
   an Index, a record of 9+ keys, a recursive data type, Any), is one parameter of a value
   codec (boundary/value-codec, from `value-desc`): a kernel type whose encodings take in
   every value of the type writ draws, in each representation (a list element is nil, a
   vector, a list or a seq; a record's optional field absent, nil or set; a data value an
   inductive of its constructors; Any and Any! any `CljM.V`, NaN included). A map or a set is a list of entries or elements whose repeated keys
   collapse, so its encodings are exactly the maps and sets with distinct keys in every
   order (keys and elements Nat Int Bool String Keyword Symbol, or tuples of them); the model claims the
   order of a map of at most 8 entries only, as Jolt's array maps keep it. A refinement
   inside one is a hypothesis over its elements (`conform-form`). Refused: a refinement built
   by a fn of the spec (:build) other than a record type's map->R, or one whose predicate sets an optional field of a record
   (writ draws values outside the representations above), a data type recursive through
   another type, keys of any other type (:unsupported-type). A law whose model recurses over
   a recursive data value is :script-failed without running the script: the recursion
   templates read lists, and on such a value they unfold its encoding until the heap runs out.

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

   Trusted for meaning, not soundness (docs/trusted-base.md, pinned): this namespace, the
   translator and the model only state theorems, which the kernel checks, but what a checked
   theorem means for the Clojure code rests on them being faithful to writ and to Jolt (tested
   by kernel evaluation, not proved). The script is untrusted."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.reachable :as reach]
            [writ.lean.state :as state]
            [writ.lean.surface.ingest :as ingest]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.callees :as callees]
            [writ.lean.clj-model.lemmas :as lem]
            [writ.lean.clj-model.proof :as proof]
            [writ.lean.clj-model.split :as split]
            [writ.lean.clj-model.state :as st]
            [writ.lean.clj-model.translate :as tr]
            [writ.kind :as kind]
            [writ.lower :as lower]
            [writ.multi :as multi]
            [writ.record :as record]
            [writ.spec.prop :refer [head?]]))

(def allowed-axioms
  "The axioms a kernel-checked law may rest on: Lean's standard three."
  #{"propext" "Quot.sound" "Classical.choice"})

(defn- unsupported! [kind msg & [data]]
  (throw (ex-info msg (merge {::reason kind} data))))

;; ── Sources ─────────────────────────────────────────────────────────────────────────────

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

(defn- source-defns
  "{name form} of the top-level forms `fs` of namespace ns-sym: its defns and defs, a closed
   multimethod as the one defn writ reads it as (writ.multi/expand-forms; a namespace it does
   not expand keeps its multimethods unread), a defrecord as its constructors (`record-defns`);
   ::methods {name #{dispatch value}} of its defmethods."
  [ns-sym fs]
  (let [expanded (try (multi/expand-forms fs) (catch Exception _ fs))
        head? (fn [f hs] (and (seq? f) (hs (first f)) (symbol? (second f))))]
    (-> (reduce (fn [acc f]
                  (cond (head? f '#{defn defn- def}) (assoc acc (second f) f)
                        (head? f '#{defrecord}) (merge acc (record-defns ns-sym f))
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
   `closed?`, which a refinement of (Closed {...}) states of the values it builds (an
   obligation that a step keeps a state Typed says it of the next state)."
  (let [closed '(fn [v ks] (clojure.core/and (clojure.core/map? v)
                                             (clojure.core/every? (fn [k] (clojure.core/contains? ks k))
                                                                  (clojure.core/keys v))))]
    {'writ.spec/closed? closed 'writ.spec.prop/closed? closed}))

(defn find-source
  "The source {:form (fn …) :ns ns-sym} of a plain `defn` var, read from its namespace's file,
   or nil. writ's own namespaces are not modelled, but for the fns of `writ-modelled`. Throws
   (:error) when the file does not read in full."
  [v]
  (let [nsym (ns-name (:ns (meta v)))
        q (symbol (str nsym) (str (:name (meta v))))]
    (if-let [f (writ-modelled q)]
      {:form f :ns 'clojure.core}
      (when-not (re-matches writ-own (str nsym))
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
  (cond (or (nil? f) (boolean? f) (string? f) (keyword? f) (int? f)
            (and (double? f) (Double/isFinite f))) true
        (or (vector? f) (set? f)) (every? data-form? f)
        (map? f) (every? data-form? (mapcat identity f))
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
                    (data-form? @v) (when (= @v (try (binding [*ns* (the-ns nsym)] (eval init))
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

(defn- conjuncts-of [f] (if (and (seq? f) (= 'and (first f))) (mapcat conjuncts-of (rest f)) [f]))

(defn- closed-record
  "Refinement r of a closed record, `(refine R (Closed {...}))`: {:base the record :pred the
   rest of its predicate (true when none)}, when its predicate says, as a conjunct, that its
   value has no keys but the record's (`(writ.spec/closed? v #{k ...})`, the keys exactly the
   record's); else nil. Its values are the record's closed ones, which the kernel reads closed
   (no other entries), as writ's check of it does."
  [r tenv]
  (let [base (let [b (:base r)] (if (symbol? b) (plain b) b))
        v (:var r)
        form (or (:pred-form r) (:pred r))
        cs (when-not (fn? form) (conjuncts-of form))
        own? (fn [c] (and (seq? c) (= 'writ.spec/closed? (first c)) (= v (second c))
                          (map? base) (= (set (keys base)) (nth c 2 nil))))]
    (when (and (map? base) (not (:build r)) (some own? cs))
      (let [more (remove own? cs)]
        {:base base
         :pred (cond (empty? more) true
                     (next more) (cons 'and more)
                     :else (first more))}))))

(defn- opt-fields
  "The keys of the optional fields of record type t (through refinements)."
  [t tenv]
  (let [t (loop [t (if (symbol? t) (plain t) t)]
            (if-let [r (refinement-of t tenv)] (recur (plain (:base r))) t))]
    (when (map? t)
      (set (for [[k ft] t :let [ft (plain ft)] :when (and (seq? ft) (= 'Opt (first ft)))] k)))))

(defn- pinned-keys
  "The record keys refinement r's predicate pins, which writ.spec.fit's fitting assocs into
   the values it builds (read with its own pred-conjuncts and conjunct-pin)."
  [r tenv]
  (let [conjuncts @(requiring-resolve 'writ.spec.fit/pred-conjuncts)
        pin @(requiring-resolve 'writ.spec.fit/conjunct-pin)
        x (:var r)
        form (or (:pred-form r) (when-not (fn? (:pred r)) (:pred r)))]
    (set (for [f (conjuncts x (:writ.spec/helpers tenv {}) form 0)
               :when (seq? f)
               :let [[_ [kind k]] (pin x f)]
               :when (= :key kind)]
           k))))

(defn- refinement-drawn!
  "Refuse refinement r when writ may draw values of it outside its base's representations:
   one built by a fn of the spec (:build) makes whatever its base's check takes (a record with
   more keys or in another order, an integer for a Double), unless the base is a scalar whose
   check is its codec's domain; one whose predicate pins an optional field of a record
   (writ.spec.fit's fitting assocs it) may have that field last, out of its key order."
  [r tenv]
  (let [base (plain (:base r))]
    (when (and (:build r) (not ('#{Nat Int Bool String Keyword Symbol} base)))
      (unsupported! :unsupported-type (str "a refinement built by " (:build r) " (its values are what the fn makes)")))
    (when (some (opt-fields base tenv) (pinned-keys r tenv))
      (unsupported! :unsupported-type "a refinement that sets an optional field of a record (assoc puts it out of key order)"))))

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

(def ^:private eq-forms
  "Kernel equality of a scalar's kernel type, for the keys of a map and the elements of a set."
  (into {} (for [t '[Nat Int Bool String]]
             [t (list 'fn ['a :- t] (list 'fn ['b :- t] '(== a b)))])))

(defn- scalar-desc [t]
  (when-let [[kty codec] (get scalar t)]
    [:scalar kty (:enc codec) (eq-forms kty)]))

(declare value-desc keyed)

(def ^:private ^:dynamic *opened*
  "An atom law-fn binds, set when a binder's type reads a record open."
  nil)

(defn- opened! [] (some-> *opened* (reset! true)))

(defn- record-desc
  "[:record fields], an open record; [:record fields :closed], a closed one (`closed-record`)."
  [t tenv self & [closed?]]
  (when-not closed? (opened!))
  (let [ks (vec (sort-by str (keys t)))]
    (cond-> [:record (mapv (fn [k] (let [ft (plain (get t k))
                                         opt? (and (seq? ft) (= 'Opt (first ft)))]
                                     [k (value-desc (if opt? (second ft) ft) tenv self) opt?]))
                           ks)]
      closed? (conj :closed))))

(defn- index-desc
  "An (Index :k R): R a record (or a refinement of one, its predicate a hypothesis of the
   law's caller), keyed by its field k."
  [t tenv self]
  (let [[_ k r] t
        closed? (atom false)
        base (loop [r (if (symbol? r) (plain r) r)]
               (if-let [ref (refinement-of r tenv)]
                 (if-let [c (closed-record ref tenv)]
                   (do (reset! closed? true) (:base c))
                   (do (refinement-drawn! ref tenv) (recur (plain (:base ref)))))
                 r))]
    (when-not (and (map? base) (contains? base k) (not (and (seq? (get base k)) (= 'Opt (plain (first (get base k)))))))
      (unsupported! :unsupported-type (str "an index of " (pr-str r) " (an index of a record keyed by a field it always has)")))
    (let [[_ fields :as rd] (record-desc base tenv self @closed?)
          i (first (keep-indexed (fn [i [fk]] (when (= fk k) i)) fields))]
      [:index i rd (keyed (second (nth fields i)) t)])))

(defn- data-desc [t tenv]
  (let [[d args] (data-of t tenv)
        h (if (seq? t) (first t) t)
        ctors (sort-by str (keys (:ctors d)))
        fields (fn [c] (mapv #(subst % (zipmap (:params d) args)) (:fields (get (:ctors d) c))))
        self t]
    [:data (str h) (vec (for [c ctors]
                          [(name c) (mapv (fn [ft] (cond (= ft self) [:self]
                                                         (mentions? ft h)
                                                         (unsupported! :unsupported-type
                                                                       (str "the data type " h " (recursive other than in a field of its own type)"))
                                                         :else (value-desc ft tenv self)))
                                          (fields c))]))]))

;; writ's Any and Any!: any data value, nil, a boolean, a number, a character, a string, a
;; keyword or a symbol, or a vector, list, seq, set, map or record of them at any depth
;; (writ.spec.gen, any-value), an Any one with no NaN in it. Their codec is the model's whole
;; universe, any `CljM.V` (`CljM.encAny` of `CljM.AnyV`, a V in a type of its own), which
;; takes in every such value, and
;; values no Clojure value is besides (an ill-formed chain, `vrep`), over which a law must
;; hold too: a stronger claim. Any's too takes in a NaN, which writ draws only of Any!, so a
;; law over Any false only at a NaN is not checked: the model's `=` makes no claim of a set
;; holding a double, so `(= x x)` could not be the hypothesis that x holds none. No fn:
;; CljM.V has none, and writ draws none of Any.
(def ^:private any-desc
  (let [v [:scalar 'CljM.AnyV "CljM.encAny" nil]]
    {'Any v 'Any! v}))

(defn- keyed
  "Key descriptor d of type t (a set's elements, a map's or an index's keys): a scalar with a
   kernel equality, so its distinct keys are Jolt's distinct keys."
  [d t]
  (when-not (letfn [(eq? [d] (case (first d)
                                :scalar (some? (nth d 3))
                                :lits true
                                :tuple (every? eq? (rest d))
                                ;; a closed record of keys, none optional (boundary/record-codec)
                                :record (and (= :closed (nth d 2 nil)) (seq (second d))
                                             (every? (fn [[_ fd opt?]] (and (not opt?) (eq? fd))) (second d)))
                                false))]
              (eq? d))
    (unsupported! :unsupported-type (str (pr-str t) " (keys and set elements of Nat, Int, Bool, String, Keyword or Symbol, or tuples or closed records of them)")))
  d)

(defn- literal-choice
  "The literals of type t when it is one literal or a choice of literals, (Or :white :black):
   writ draws exactly those values. Else nil."
  [t]
  (cond (kind/literal-type? t) [t]
        (and (seq? t) (= 'Or (first t)) (next t) (every? kind/literal-type? (rest t))) (vec (distinct (rest t)))))

(defn- coll-desc
  "value-desc of t, a type whose head is a collection's (Opt, Tuple, List, Vec, Set, Map, Index)."
  [head t tenv self]
  (case head
    Opt [:opt (value-desc (second t) tenv self)]
    Tuple (into [:tuple] (map #(value-desc % tenv self) (rest t)))
    List [:list (value-desc (second t) tenv self)]
    Vec [:vec (value-desc (second t) tenv self)]
    Set [:set (keyed (value-desc (second t) tenv self) t)]
    Map [:map (keyed (value-desc (nth t 1) tenv self) t) (value-desc (nth t 2) tenv self)]
    Index (index-desc t tenv self)))

(defn value-desc
  "The value descriptor (writ.lean.clj-model.boundary/value-codec) of writ type `t`: one
   kernel type whose encodings take in every value of t writ draws, in each representation.
   A refinement is its base (its predicate a hypothesis, `conform-form`). A literal or a
   choice of literals is an inductive of its literals ([:lits ls]), its encodings exactly them."
  [t tenv & [self]]
  (let [t (if (symbol? t) (plain t) t)
        head (when (seq? t) (plain (first t)))]
    (cond
      (and (not (refinement-of t tenv)) (literal-choice t)) [:lits (literal-choice t)]
      (refinement-of t tenv) (if-let [c (closed-record (refinement-of t tenv) tenv)]
                               (record-desc (:base c) tenv self true)
                               (do (refinement-drawn! (refinement-of t tenv) tenv)
                                   (value-desc (:base (refinement-of t tenv)) tenv self)))
      (and (symbol? t) (scalar-desc t)) (scalar-desc t)
      (any-desc t) (any-desc t)
      ('#{Double Float Double! Float!} t) [:scalar 'Float "CljM.encFloat" nil]
      ('#{Opt Tuple List Vec Set Map Index} head) (coll-desc head t tenv self)
      (map? t) (record-desc t tenv self)
      (data-of t tenv) (data-desc t tenv)
      (= '-> head) (unsupported! :out-of-scope "a forall over fns")
      :else (unsupported! :unsupported-type (str "the type " (pr-str t))))))

(declare conform-form)

(defn- conform-every
  "`(every? (fn [e] c) coll)` with c conform-form of type `et` over a fresh e, or nil."
  [et coll tenv]
  (let [e (gensym "e")]
    (when-let [c (conform-form et e tenv)]
      (list 'clojure.core/every? (list 'fn [e] c) coll))))

(defn- conform-map [t x tenv]
  (let [ck (conform-every (nth t 1) (list 'clojure.core/keys x) tenv)
        cv (conform-every (nth t 2) (list 'clojure.core/vals x) tenv)]
    (when (or ck cv)
      (list 'clojure.core/and (or ck true) (or cv true)))))

(defn- conform-record [t x tenv]
  (let [cs (keep (fn [[k ft]]
                   (let [ft (plain ft)
                         fx (list 'clojure.core/get x k)]
                     (if (and (seq? ft) (= 'Opt (first ft)))
                       (when-let [c (conform-form (second ft) fx tenv)]
                         (list 'clojure.core/or (list 'clojure.core/nil? fx) c))
                       (conform-form ft fx tenv))))
                 (sort-by (comp str key) t))]
    (when (seq cs) (cons 'clojure.core/and cs))))

(defn- conform-data [t x tenv]
  (let [[d args] (data-of t tenv)
        h (if (seq? t) (first t) t)
        fields (fn [c] (mapv #(subst % (zipmap (:params d) args)) (:fields (get (:ctors d) c))))
        arms (for [c (sort-by str (keys (:ctors d)))
                   :let [cs (keep-indexed (fn [i ft]
                                            (when-not (mentions? ft h)
                                              (conform-form ft (list 'clojure.core/nth x (inc i)) tenv)))
                                          (fields c))]
                   :when (seq cs)]
               [(keyword (name c)) (cons 'clojure.core/and cs)])]
    (when (seq arms)
      (when (some (fn [c] (some #(mentions? % h) (fields c))) (keys (:ctors d)))
        (unsupported! :unsupported-type (str "a refinement inside the recursive data type " h)))
      ;; a data value is one of its constructors: the others' fields hold no refinement
      (concat (list 'clojure.core/case (list 'clojure.core/first x)) (apply concat arms) [true]))))

(defn- conform-refinement [r x tenv]
  (let [{v :var base :base} r
        c (closed-record r tenv)
        ;; a closed record's codec has no other entries: what remains is the rest of its predicate
        own (list 'clojure.core/let [v x] (if c (:pred c) (refinement-pred r)))]
    (if-let [c (conform-form base x tenv)] (list 'clojure.core/and c own) own)))

(defn- conform-form
  "A Clojure form over `x` true when the refinements inside type `t` hold of it (a refinement's
   predicate, at every depth), or nil when t has none."
  [t x tenv]
  (let [t (if (symbol? t) (plain t) t)
        head (when (seq? t) (plain (first t)))]
    (cond
      (refinement-of t tenv) (conform-refinement (refinement-of t tenv) x tenv)
      (#{'List 'Vec 'Set} head) (conform-every (second t) x tenv)
      (= 'Opt head) (when-let [c (conform-form (second t) x tenv)] (list 'clojure.core/or (list 'clojure.core/nil? x) c))
      (= 'Map head) (conform-map t x tenv)
      (= 'Index head) (conform-every (nth t 2) (list 'clojure.core/vals x) tenv)
      (= 'Tuple head) (let [cs (keep-indexed (fn [i et] (conform-form et (list 'clojure.core/nth x i) tenv)) (rest t))]
                        (when (seq cs) (cons 'clojure.core/and cs)))
      (map? t) (conform-record t x tenv)
      (data-of t tenv) (conform-data t x tenv)
      :else nil)))

(defn- param-codec
  "The parameter codec of value descriptor d: its encoder, and whether its values hold a
   recursive data type (a recursive model over one is not argued by the script)."
  [d]
  (let [c (b/value-codec d)]
    [(:ty c) (cond-> {:enc (:enc c)}
               (some #{[:self]} (tree-seq coll? seq d)) (assoc :recursive-data? true))]))

(defn- value-case
  "One case: a parameter of the value codec of t, its nested refinements a hypothesis."
  [t tenv counter & [desc]]
  (let [[ty codec] (param-codec (or desc (value-desc t tenv)))
        p (fresh counter "v")
        h (conform-form t p tenv)]
    {:binders [[p ty codec]] :hyps (if h [h] []) :form p}))

(defn- list-cases [elem counter reps tenv]
  (let [pe (plain elem)
        [kty] (get scalar pe)]
    (if (and kty (list-elements pe))
      (vec (for [rep reps]
             (if (= :nil rep)
               {:binders [] :hyps [] :form nil}
               (let [p (fresh counter "xs")]
                 {:binders [[p (list 'List kty) (b/list-rep-codec rep kty)]] :hyps [] :form p}))))
      (let [d (value-desc elem tenv)]
        (vec (for [rep reps]
               (if (= :nil rep)
                 {:binders [] :hyps [] :form nil}
                 (let [[ty codec] (param-codec [({:vector :vec :list :plist :seq :lseq} rep) d])
                       p (fresh counter "xs")
                       h (conform-form (list 'List elem) p tenv)]
                   {:binders [[p ty codec]] :hyps (if h [h] []) :form p}))))))))

(declare cases record-cases)

(defn- record-built?
  "Is refinement r a defrecord's record type (writ.spec/record-type): its values `(map->R m)`
   of its base's values m (writ.spec.fit draws them so, and moves an integer inside one, which
   is map->R of the base value moved the same way)?"
  [r]
  (and (:record r) (symbol? (:build r)) (= (str "map->" (:name r)) (name (:build r)))))

(defn- refinement-cases [r tenv counter]
  (let [{v :var base :base} r
        pred (refinement-pred r)]
    (if (record-built? r)
      ;; a record's predicate is writ.spec/record-of? its class, true of what map->R makes
      (let [own? (= pred (list 'writ.spec/record-of? v (str (:name r))))]
        (mapv (fn [c] (let [c (update c :form #(list (:build r) %))]
                        (cond-> c (not own?) (update :hyps conj (list 'clojure.core/let [v (:form c)] pred)))))
              (cases base tenv counter)))
      (if-let [cr (closed-record r tenv)]
        ;; a closed record: its named entries alone, the rest of its predicate a hypothesis
        (mapv (fn [c] (cond-> c (not (true? (:pred cr))) (update :hyps conj (list 'clojure.core/let [v (:form c)] (:pred cr)))))
              (record-cases (:base cr) tenv counter true))
        (do (refinement-drawn! r tenv)
            (mapv (fn [c] (update c :hyps conj (list 'clojure.core/let [v (:form c)] pred)))
                  (cases base tenv counter)))))))

(defn- fn-cases [t counter]
  (let [ts (mapv plain (rest t))
        _ (when (or (< (count ts) 2) (not-every? #(and (symbol? %) (scalar %)) ts))
            (unsupported! :unsupported-type
                          (str "a fn of " (pr-str t) " (fns of Nat, Int, Bool, String, Keyword or Symbol"
                               " arguments to one of them)")))
        [kts cs] [(mapv (comp first scalar) ts) (mapv (comp second scalar) ts)]
        codec (b/fn-codec (pop kts) (pop cs) (peek kts) (peek cs))
        p (fresh counter "f")]
    [{:binders [[p (reduce (fn [acc k] (list '=> k acc)) (peek kts) (rseq (pop kts))) codec]]
      :hyps [] :form p}]))

(def ^:private any-value
  "The codec of a parameter that is any value of the model (`CljM.encV`, the identity)."
  {:enc "CljM.encV"})

(def ^:private ^:dynamic *plain-rest*
  "Whether an open record's other entries are taken plain: no seq of unknown order and no
   infinite seq among them (translate/plain-head, `CljM.plainRest`), a hypothesis of the law.
   A law that compares two records built from one with writ.spec/same needs it: same of a
   value with itself is answered (CljM.sameId_self) only of a plain one, since the model
   tells neither the order of such a seq nor the end of an infinite one. `attempt` tries a
   law without it first, and with it only when that stopped on the other entries."
  false)

(defn- open-record
  "Case c of a record's named entries (its :form a map form) as an open record: those
   entries and any others, a parameter r of any value whose entries, those with none of the
   record's keys ks, are the others (translate/open-head, `CljM.openRec`), in an order the
   model does not claim. writ reads a record type as open (README, Records): a map with keys
   the record does not name conforms, and holds each key it names among its named entries or
   not at all (an Opt key absent). Under `*plain-rest*` the other entries plain is a hypothesis."
  [c ks counter]
  (opened!)
  (let [r (fresh counter "rest")]
    (cond-> (-> c
                (update :binders conj [r 'CljM.V any-value])
                (update :form #(list tr/open-head % r ks)))
      *plain-rest* (update :hyps conj (list tr/plain-head r ks)))))

(defn- record-cases
  "The cases of record type t: open (its named entries and any others, `open-record`), or,
   `closed?`, its named entries alone. Either is a map whose order the model does not claim
   (`CljM.openRec`): writ draws a record in key order, but a value of its type built by code
   may have its keys in any order. An open record of 9+ keys is one too (a hash map: its
   order is not claimed either way) when its fields have at most `max-cases` cases together,
   so its other entries are a parameter of their own as an array map's are; else, and a
   closed one of 9+ keys, it is one parameter of its value codec (boundary, [:record …])."
  [t tenv counter & [closed?]]
  (let [ks (vec (sort-by str (keys t)))
        field-cases (fn [counter]
                      (mapv (fn [k] (let [ft (get t k)]
                                      (if (and (seq? ft) (= 'Opt (plain (first ft))))
                                        (into [{:binders [] :hyps [] :form ::absent}
                                               {:binders [] :hyps [] :form nil}]
                                              (cases (second ft) tenv counter))
                                        (cases ft tenv counter))))
                            ks))
        ;; counted on a counter of its own; a field the product cannot take leaves the codec's
        fits? (fn [] (try (<= (reduce * (map count (field-cases (atom 0)))) max-cases)
                          (catch clojure.lang.ExceptionInfo ex
                            (if (::reason (ex-data ex)) false (throw ex)))))]
    (if (and (> (count ks) 8) (or closed? (not (fits?))))
      [(value-case t tenv counter (record-desc t tenv nil closed?))]
      (mapv #(if closed? (update % :form (fn [m] (list tr/open-head m nil ks))) (open-record % ks counter))
            (product (field-cases counter)
                     (fn [vs] (apply array-map (mapcat (fn [k v] (when-not (= ::absent v) [k v])) ks vs))))))))

(defn- data-cases [t tenv counter]
  (let [[d args] (data-of t tenv)
        h (if (seq? t) (first t) t)
        ctors (sort-by str (keys (:ctors d)))
        fields (fn [c] (mapv #(subst % (zipmap (:params d) args)) (:fields (get (:ctors d) c))))]
    (if (some (fn [c] (some #(mentions? % h) (fields c))) ctors)
      [(value-case t tenv counter)]
      (vec (mapcat (fn [c] (product (mapv #(cases % tenv counter) (fields c))
                                    (fn [vs] (into [(keyword (name c))] vs))))
                   ctors)))))

(defn- choice-cases
  "The cases of (Or A …): of literals l1 … lk, one case of k-1 Bool parameters, the value
   `(if c1 l1 (if c2 l2 … lk))`, which is each literal for some choice and no other value;
   else the cases of each part."
  [t tenv counter]
  (let [as (rest t)]
    (if (every? kind/literal-type? as)
      (let [[kty codec] (scalar 'Bool)
            ps (vec (repeatedly (dec (count as)) #(fresh counter "c")))]
        [{:binders (mapv (fn [p] [p kty codec]) ps) :hyps []
          :form (reduce (fn [acc [p l]] (list 'if p l acc)) (last as) (reverse (map vector ps (butlast as))))}])
      (vec (mapcat #(cases % tenv counter) as)))))

(defn- finite-literals
  "The values of type t when they are finitely many literals (through refinements that are
   aliases, no predicate of their own): Bool, a literal, or a choice of literals; else nil."
  [t tenv]
  (let [t (if (symbol? t) (plain t) t)
        r (refinement-of t tenv)]
    (cond (and r (true? (refinement-pred r)) (not (:build r))) (finite-literals (:base r) tenv)
          r nil
          (= 'Bool t) [true false]
          (kind/literal-type? t) [t]
          (and (seq? t) (= 'Or (first t)) (next t) (every? kind/literal-type? (rest t))) (vec (distinct (rest t)))
          :else nil)))

(defn- literal-set-cases
  "The cases of (Set T), T of finitely many literals l1 … lk: one case of k Bool parameters,
   the set `#{}` with each li conj'd where ci holds, which is each subset of them for some
   choice and no other value. The model claims no order of a set's elements, so building it
   in one order says nothing of any other."
  [ls counter]
  (let [[kty codec] (scalar 'Bool)
        ps (vec (repeatedly (count ls) #(fresh counter "c")))
        ss (vec (repeatedly (count ls) #(fresh counter "s")))
        binds (vec (mapcat (fn [p s prev l] [s (list 'if p (list 'clojure.core/conj prev l) prev)])
                           ps ss (cons #{} ss) ls))]
    [{:binders (mapv (fn [p] [p kty codec]) ps) :hyps []
      :form (list 'clojure.core/let binds (peek ss))}]))

(defn- literal-map-cases
  "The cases of (Map K T), K finitely many literals l1 … lk: each key absent or one of T's
   cases, so each map of them for some case and no other value. A case's map is built from a
   hash set of its entries, `(into {} (hash-set [li vi] …))`, a map whose order the model
   does not claim (colls: `CljM.V.vumap`, any order of its entries), so a case says nothing
   of the order writ's map iterates in: a law that reads it is not checked."
  [ls t tenv counter]
  (product (mapv (fn [_] (into [{:binders [] :hyps [] :form ::absent}] (cases t tenv counter))) ls)
           (fn [vs] (list 'clojure.core/into {}
                          (cons 'clojure.core/hash-set
                                (keep (fn [[l v]] (when-not (= ::absent v) [l v])) (map vector ls vs)))))))

(defn- literal-keys
  "The literal keys of map type `t` when they are finitely many literals other than Bool's,
   whose plain value case already takes them: else nil."
  [t head tenv]
  (when (and head (= 'Map (plain head)) (not= 'Bool (plain (nth t 1))))
    (finite-literals (nth t 1) tenv)))

(defn- value-cases
  "The cases of a set, map or index type `t` (head `head`), or one writ describes as a
   value: a set of finitely many literals as each subset of them, a map keyed by finitely
   many literals as each choice of its keys and values (`literal-map-cases`), else one
   value case."
  [t head tenv counter]
  (if-let [ls (and head (= 'Set (plain head)) (finite-literals (second t) tenv))]
    (literal-set-cases ls counter)
    (if-let [ls (literal-keys t head tenv)]
      (literal-map-cases ls (nth t 2) tenv counter)
      [(value-case t tenv counter)])))

(defn cases
  "The cases of writ type `t`: [{:binders [[sym kernel-type codec] …] :hyps [form …] :form
   form}]. `tenv` is the spec's type environment (data types, :writ.spec/refines)."
  [t tenv counter]
  (let [t (if (symbol? t) (plain t) t)
        head (when (seq? t) (first t))]
    (cond
      (refinement-of t tenv) (refinement-cases (refinement-of t tenv) tenv counter)
      ;; a literal is the one value it is
      (kind/literal-type? t) [{:binders [] :hyps [] :form t}]
      (= 'Or head) (choice-cases t tenv counter)
      (and (symbol? t) (scalar t))
      (let [[kty codec] (scalar t) p (fresh counter (str/lower-case (str t)))]
        [{:binders [[p kty codec]] :hyps [] :form p}])
      (= '-> head) (fn-cases t counter)
      (= 'Vec head) (list-cases (second t) counter [:vector] tenv)
      (= 'List head) (list-cases (second t) counter [:vector :list :seq :nil] tenv)
      ('#{Double Float Double! Float!} t)
      (let [p (fresh counter "d")]
        [{:binders [[p 'Float (b/float-codec)]] :hyps [] :form p}])
      (or (any-desc t) (and head ('#{Set Map Index} (plain head)))) (value-cases t head tenv counter)
      (= 'Tuple head) (product (mapv #(cases % tenv counter) (rest t)) vec)
      (= 'Opt head) (into [{:binders [] :hyps [] :form nil}] (cases (second t) tenv counter))
      (map? t) (record-cases t tenv counter)
      (data-of t tenv) (data-cases t tenv counter)
      :else (unsupported! :unsupported-type (str "the type " (pr-str t))))))

;; ── The law as a function ───────────────────────────────────────────────────────────────

;; forall, exists, => and and are writ's syntax, read by name as writ reads them
;; (writ.spec.prop/head?); throws? is a macro, recognised by the var it resolves to.

(defn- leading-foralls [p]
  (loop [p p bs []]
    (if (head? p "forall")
      (let [[_ bv body] p] (recur body (into bs (partition 2 bv))))
      [bs p])))

(defn- check-scope! [body]
  (doseq [f (tree-seq coll? seq body)]
    (cond (head? f "forall") (unsupported! :out-of-scope "a nested forall")
          (head? f "exists") (unsupported! :out-of-scope "an exists"))))

(defn- writ-throws-var?
  "Does symbol s name writ's `throws?` (the macro writ.spec/throws?) in the spec's namespace?
   writ evaluates a law there, so a fn of the target or the spec named throws? (qualified to
   it) is called, not writ's."
  [s]
  (let [v (try (ns-resolve (the-ns (or *spec-ns* (ns-name *ns*))) s) (catch Exception _ nil))]
    (and (var? v) (= 'writ.spec (ns-name (:ns (meta v)))) (= 'throws? (:name (meta v))))))

(defn- mark-throws
  "Form f with each occurrence of writ's `throws?` free under `bound` written
   writ.spec/throws?; a local of that name, and anyone else's throws?, are left alone."
  [f bound]
  (lower/transform-free f (set bound) (fn [s] (if (writ-throws-var? s) 'writ.spec/throws? s))))

(defn- writ-throws?
  "Is f a call of writ's `throws?` (a form mark-throws has marked)?"
  [f]
  (and (seq? f) (= 'writ.spec/throws? (first f))))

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
  (cond (and (writ-throws? f) (= 2 (count f))) (list 'clojure.core/let ['_ (throws-free (second f))] false)
        (seq? f) (apply list (map throws-free f))
        (vector? f) (mapv throws-free f)
        (map? f) (into {} (map (fn [[k v]] [(throws-free k) (throws-free v)])) f)
        (set? f) (set (map throws-free f))
        :else f))

(defn- says-throws? [prop]
  (let [[bs body] (leading-foralls prop)]
    (boolean (some writ-throws? (tree-seq coll? seq (mark-throws body (map first bs)))))))

(defn- body-form
  "The law's body as a Clojure expression whose truthiness is the law's: an implication's
   hypothesis false is true (writ skips the case)."
  [p]
  (cond (head? p "=>") (list 'if (body-form (nth p 1)) (body-form (nth p 2)) true)
        (and (head? p "and") (= 'and (first p))) (cons 'clojure.core/and (map body-form (rest p)))
        :else p))

(defn- arity-calls
  "Form f with each call `(ns/g%n a …)` of n arguments, where ns/g%n names no var and ns/g
   does, a call `(ns/g a …)`: writ names the arities of a multi-arity fn g%n (writ.arity), and
   the tester runs such a law by calling g with n arguments, which picks that arity."
  [f]
  (cond
    (and (seq? f) (= 'quote (first f))) f
    (seq? f) (let [[h & args] f
                   [_ base n] (when (and (symbol? h) (namespace h)) (re-matches #"(.+)%(\d+)" (name h)))
                   v? #(var? (try (resolve %) (catch Exception _ nil)))
                   b (when base (symbol (namespace h) base))]
               (if (and b (= (count args) (parse-long n)) (not (v? h)) (v? b))
                 (apply list b (map arity-calls args))
                 (apply list (map arity-calls f))))
    (vector? f) (mapv arity-calls f)
    (map? f) (into {} (map (fn [[k v]] [(arity-calls k) (arity-calls v)])) f)
    :else f))

(defn law-fn
  "The law `prop` (qualified, leading foralls) as [{:params [sym :- T …] :codecs [...] :fn (fn
   …)} …], one per case of its binders' representations. `throw-mode?`: `throws?` is kept,
   for the throw-mode translation (writ.lean.clj-model.throws), not made throws-free."
  [prop tenv & [throw-mode?]]
  (let [[bs body] (leading-foralls (arity-calls prop))
        _ (check-scope! body)
        body (mark-throws body (map first bs))
        counter (atom 0)
        opened (atom false)
        per-binder (binding [*opened* opened] (mapv (fn [[_ t]] (cases t tenv counter)) bs))
        combos (reduce (fn [acc cs] (for [xs acc c cs] (conj xs c))) [[]] per-binder)
        _ (when (> (count combos) max-cases)
            (unsupported! :unsupported-type (str "more than " max-cases " representations to cover")))]
    (for [cs combos
          :let [binders (vec (mapcat :binders cs))
                hyps (vec (mapcat :hyps cs))
                lets (vec (mapcat (fn [[x _] c] [x (:form c)]) bs cs))
                ;; declared vars a law sets with with-vars are state passed through the
                ;; fns that touch them (writ.lean.clj-model.state)
                {test :form state :touches vars :vars}
                (st/rewrite-law-body (body-form (if throw-mode? body (throws-free body)))
                                     (or *spec-ns* (ns-name *ns*)) find-source)
                checked (list 'if test true '(throw (ex-info "the law does not hold" {})))
                guarded (if (seq hyps) (list 'if (cons 'clojure.core/and hyps) checked true) checked)]]
      {:params (vec (mapcat (fn [[p t _]] [p :- t]) binders))
       :codecs (mapv #(nth % 2) binders)
       :fn (list 'fn (mapv first binders) (if (seq lets) (list 'clojure.core/let lets guarded) guarded))
       :state (when (seq state) {:vars vars :touches state})
       :open-records? @opened})))

;; ── Proving ─────────────────────────────────────────────────────────────────────────────

(defonce ^:private counter (atom 0))

(def ^:private ^:dynamic *names*
  "The counter that numbers a law's model names: a check's own (check-laws, which starts
  from Init each time, so its names are the same whatever ran before), else the process's."
  nil)

(defn- kname [spec-ns law i]
  (let [m #(str/replace (str %) #"[^A-Za-z0-9]" "_")]
    (str "law." (m spec-ns) "." (m law) "." i "_" (swap! (or *names* counter) inc))))

(defn- outcome [kind detail] {:kernel :not-checked :reason kind :detail detail})

(defn- classify
  "The outcome of a failure `t` of the route."
  [t over?]
  (let [d (ex-data t)
        limit (or (config/stop-limit t) over?)]
    (cond (::reason d) (outcome (::reason d) (ex-message t))
          limit (outcome (if (= :heartbeats limit) :budget :timeout) (ex-message t))
          (= :clj/refused (:kind d)) (outcome :unsupported-form (str (name (:reason d)) ": " (pr-str (:form d))))
          (= :clj-model/no-codec (:kind d)) (outcome :unsupported-type (ex-message t))
          ;; the meta layer and tactics fail with ex-info; anything else (a missing
          ;; namespace, a host error) is not the script's failure
          (not (instance? clojure.lang.ExceptionInfo t)) (outcome :error (or (ex-message t) (str t)))
          :else (outcome :script-failed (first (str/split-lines (or (ex-message t) (str t))))))))

(defn- refuse-recursive-data!
  "Throw when law model `n` recurses over a recursive data value: the recursion templates read
   lists, so the script cannot argue it, and on such a value it only unfolds the encoding, until
   the budget runs out (the deadline is polled throughout; before it was, until the heap did)."
  [n]
  (when (and (some :recursive-data? (:codecs (b/info n))) (proof/recursive-model? n))
    (throw (ex-info "the script argues recursion over lists, not over a recursive data value" {}))))

(defn- script-after!
  "The script's proof of law model `n`, after the kernel's decision of it failed with `t`; when
   `t` is the budget running out, `t` again: the script is not started past the deadline (it
   would have done work off the clock, the model's lemmas, before its first look at it)."
  [n t]
  (when (config/budget-error? t) (throw t))
  (b/prove-conforms! n []))

(defn- open-rest?
  "Did the proof stop on an open record's other entries (writ.lean.clj-model.split)?"
  [t]
  (boolean (::split/open-rest (ex-data t))))

(defn- split-or-script!
  "Prove law model `n` by reduction, split where a decision is stuck (writ.lean.clj-model.split),
   and by the script what that cannot; not when the reduction is stuck on an open record's
   other entries, which the script knows no more of (it would spend the budget, or the
   memory, before it gave up)."
  [n]
  (try (split/check-split-conforms! n)
       (catch Throwable t
         (if (open-rest? t) (throw t) (script-after! n t)))))

(defn- with-lemmas!
  "Law model `n` proved by the check's kernel-checked lemmas (writ.lean.clj-model.lemmas), when
   one speaks of a fn its model calls: :proved, or nil when none does or the script fails (the
   law is then tried as if there were none). Not in throw mode, whose models the lemmas'
   theorems do not speak of."
  [n mode]
  (when-not mode
    (try (when-let [s (lem/script n)] (b/prove-conforms! n s))
         (catch Throwable t
           (when (config/budget-error? t) (throw t))
           nil))))

(defn- prove-case!
  "Prove the conformance of law model `n` by the model's script; in throw mode, or over a fn
   binder, a law over a list the script does not prove is tried again by induction on its
   lists (proof/throw-induction-script: a throw inside a callback, or what an unknown fn
   answers, depends on the elements in order)."
  [n mode]
  (refuse-recursive-data! n)
  (or (with-lemmas! n mode)
   (try (cond
         ;; a law with no binders is closed: the kernel decides it by evaluating its model
         ;; (Eq.refl, kernel reduction alone, once), a model checker's certificate law among them
         (empty? (:params (b/info n)))
         (try (b/check-closed-conforms! n)
              (catch Throwable t (script-after! n t)))
         ;; one over a few Bool parameters (finite values: tuples, records, choices of
         ;; literals): the kernel evaluates it at each of their values
         (and (<= (count (:pairs (b/info n))) b/max-finite-params)
              (every? #(= 'Bool (second %)) (:pairs (b/info n))))
         (try (b/check-finite-conforms! n)
              (catch Throwable t (script-after! n t)))
         ;; else by reduction and splits, or the script
         :else (split-or-script! n))
       (catch Throwable t
         (let [{:keys [pairs codecs]} (b/info n)
               pairs (mapv (fn [[p ty]] [p ty]) pairs)]
           (if (and (not (config/budget-error? t))
                    (not (open-rest? t))
                    (or (= :throw mode) (some :fn-arity codecs))
                    (some (fn [[_ ty]] (= 'List (if (seq? ty) (first ty) ty))) pairs))
             (try (b/prove-conforms! n (proof/throw-induction-script n pairs))
                  (catch Throwable _ (throw t)))
             (throw t)))))))

(defn- state-override
  "The callees source override for a law case's declared vars (`law-fn`'s :state): each fn
   that touches them modelled by its state-passing source (writ.lean.clj-model.state), any
   other as `outer` models it."
  [{:keys [vars touches]} outer]
  (if (empty? touches)
    outer
    (let [o (st/source-override vars touches find-source)]
      {:variant (str (:variant o) (some->> (:variant outer) (str "+")))
       :source (fn [v] (or ((:source o) v) (when-let [f (:source outer)] (f v))))})))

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
        (binding [callees/*source-override* (state-override (:state f) callees/*source-override*)]
          (b/define-modelled! n (:params f) 'Bool (:fn f) spec-ns (cond-> {:codecs (:codecs f)} mode (assoc :mode mode)))
          (prove-case! n mode))
        (recur more (inc i) (conj thms {:name (str n ".conforms") :model (str n ".clj")
                                        :codecs (mapv :enc (:codecs f))}))))))

(defn- open-records-failure
  "Failure t of the script on law cases fns, as :open-record when a binder's type reads a
   record open and the script failed or ran out of time: the law may hold of a record's named
   keys alone, but the model reads it with any other keys too."
  [t fns]
  (let [d (ex-data t)]
    (if (and (some :open-records? fns)
             (not (::reason d)) (instance? clojure.lang.ExceptionInfo t)
             (not (#{:clj/refused :clj-model/no-codec} (:kind d))))
      (ex-info (str "a record type is open, so the law ranges over records with keys they do not name, and"
                    " the proof did not show it whatever those are (" (first (str/split-lines (or (ex-message t) "")))
                    "); a record whose values have no other keys is (refine R (Closed {...}))")
               {::reason :open-record} t)
      t)))

(def ^:private same-names '#{writ.spec/same writ.spec.surface/same writ.prove.term/same})

(defn- uses-same? [prop]
  (boolean (some same-names (tree-seq coll? seq prop))))

(def plain-rest-assumption
  "What a law checked under `*plain-rest*` assumes (its outcome's :assumes)."
  "an open record's other entries hold no seq of unknown order and no infinite seq")

(defn- prove-open
  "prove-cases of the law's cases, a failure on an open record's other entries an
   :open-record one; when that stopped a law that uses writ.spec/same, tried again with the
   other entries plain (`*plain-rest*`), the outcome then saying so (:assumes)."
  [spec-ns law-name prop tenv]
  (let [fns (vec (law-fn prop tenv))]
    (try (prove-cases spec-ns law-name fns nil)
         (catch Throwable t
           (let [t (open-records-failure t fns)]
             (if (and (= :open-record (::reason (ex-data t))) (uses-same? prop))
               (try (let [o (binding [*plain-rest* true]
                              (prove-cases spec-ns law-name (vec (law-fn prop tenv)) nil))]
                      (cond-> o (= :checked (:kernel o)) (assoc :assumes plain-rest-assumption)))
                    (catch Throwable t2
                      (throw (if (config/budget-error? t2) t2 t))))
               (throw t)))))))

(defn- attempt
  "check-law's attempt, once its deadline is bound: the outcome."
  [spec-ns law-name prop tenv over?]
  (try
    (prove-open spec-ns law-name prop tenv)
    (catch Throwable t
      (let [o (classify t (over?))]
        (if-not (and (#{:script-failed :open-record} (:reason o)) (says-throws? prop))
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

(defn- attempt-law
  "check-law's attempt, its limits bound (`over?`: the limit past, or nil): the outcome,
   without :ms."
  [spec-ns law-name prop tenv opts over?]
  (binding [*spec-ns* spec-ns
            callees/*find-source* find-source
            callees/*find-constant* find-constant
            callees/*source-override* (some-> (::guards opts) requires-override)
            a/*verbose* false]
    (attempt spec-ns law-name prop tenv over?)))

(defn- committed-if-checked
  "The outcome of `attempt` (a fn), its declarations committed to the session only when it is
   :checked, as a Lean command adds its declarations to the env only when it succeeds
   (writ.lean.core/atomically): any other outcome, a check stopped by its budget among them,
   leaves none of its declarations, and nothing another thread committed meanwhile is lost."
  [attempt]
  (try
    (a/atomically #(let [o (attempt)]
                     (if (= :checked (:kernel o))
                       o
                       (throw (ex-info "not checked: nothing to commit" {::uncommitted o})))))
    (catch clojure.lang.ExceptionInfo e
      (let [d (ex-data e)]
        (cond (contains? d ::uncommitted) (::uncommitted d)
              (= :commit-conflict (:kind d)) (outcome :commit-conflict (ex-message e))
              :else (throw e))))))

(defn check-law
  "Try to kernel-check law `law-name` of `spec-ns`, its proposition `prop` qualified, under the
   spec's type environment `tenv`, in the current session (the model and codecs installed).
   opts :max-heartbeats (default config/*max-heartbeats*) bounds the whole attempt, counted in
   the meta layer's and the kernel's heartbeats, so the verdict is the same on any machine;
   :timeout-ms (default config/*timeout-ms*) is a wall-clock safety stop for what heartbeats do
   not count. `writ.spec/same` is the model's `CljM.sameS` (= with a NaN the same as a NaN,
   the same term at once), wherever the law uses it; a law over an open record that it
   needs compared with itself is checked with the record's other entries plain, and its
   outcome says so (:assumes, `prove-open`). A law that uses `throws?` and whose throws-free model the script does not prove
   is tried again in throw mode (writ.lean.clj-model.throws: its model is `R.toOpt` of a result
   that tells a throw from no claim, so the conformance statement is the same). Returns
   {:kernel :checked :theorems [{:name :model :codecs [enc …]}] :axioms […]} (:mode :throw when
   proved in throw mode) or {:kernel :not-checked :reason k :detail s}, :reason :budget when
   the heartbeats ran out and :timeout when the safety stop did. Either carries :heartbeats,
   those the attempt spent, :ms, its wall time, and :charged-ms, the part of it charged to the
   safety stop; work off the clock (config/off-the-clock: the model's lemmas) spends neither."
  [spec-ns law-name prop tenv opts]
  (let [[max-beats timeout-ms] (config/limits opts)
        t0 (System/nanoTime)
        deadline (+ t0 (* 1000000 (long timeout-ms)))
        hb (config/heartbeats-left max-beats)
        ;; the limit past: the deadline as work off the clock moved it on (config/off-the-clock)
        over? #(cond (neg? @hb) :heartbeats
                     (> (System/nanoTime) (or config/*deadline* deadline)) :wall-clock)
        off (volatile! 0)
        ;; off: the time of the attempt's work off the clock, in nanoseconds
        o (committed-if-checked #(config/with-limits hb deadline
                                   (try (attempt-law spec-ns law-name prop tenv opts over?)
                                        (finally (vreset! off (config/off-clock-ns deadline))))))
        ms (quot (- (System/nanoTime) t0) 1000000)]
    (assoc o :ms ms :charged-ms (max 0 (- ms (quot @off 1000000)))
           :heartbeats (config/heartbeats-spent hb max-beats))))

;; ── The session ─────────────────────────────────────────────────────────────────────────

(defonce ^:private model-env
  ;; Init with the model, its codecs and the proofs' lemma library installed
  (atom nil))

(defonce ^:private base-env
  ;; model-env as built: where every check's session starts. Fixed once built, so no check
  ;; starts from what an earlier one added
  (atom nil))

(defonce ^:private lemma-env
  ;; model-env with the lemmas of the model's ops the checks so far needed (proof/*shared*):
  ;; made once, and taken from here into a check's own env only for the ops it uses. No
  ;; session starts from it: a check that did would carry every lemma any earlier check made
  ;; in its simp set, and its heartbeats, so its verdict at the budget's edge, would depend
  ;; on what ran before it (writ-c7d.133)
  (atom nil))

(defn- build-session!
  "Admit Init and install the model, codecs and lemma library in the current session: the
   session's base. Off the clock (it is no law's work, and Init is admitted once), and as one
   build (writ.lean.core/atomically): when it throws, none of it is in the session, so no later
   call takes a half-built session for a ready one (ensure-session! knows one by the model's
   CljM.decSym)."
  []
  (let [e (config/off-the-clock
           #(a/atomically
             (fn []
               (a/init!)
               (binding [a/*verbose* false]
                 (m/install-model!)
                 (b/install-codecs!)
                 (proof/install-library!))
               @state/lean-env)))]
    (reset! model-env e)
    (reset! lemma-env e)
    (reset! base-env e)))

(defn- model-session? [e] (boolean (and e (env/lookup e (name/from-string "CljM.decSym")))))

(defn ensure-session!
  "Make the current env writ's Init with the model, codecs and lemma library installed, once
   per process (admitting Init takes about a minute); later calls keep the env the earlier
   laws grew."
  []
  (locking base-env
    (when-not (model-session? @state/lean-env)
      (if-let [e @base-env]
        (swap! state/lean-env #(if (model-session? %) % e))
        (build-session!)))
    :ready))

(defn- in-own-session
  "f's value, f run in a session of its own that starts from env `e`: its env and structure
   registry are private, so none of f's declarations reaches the process's session, and no
   build another thread commits there meanwhile is lost or seen."
  [e f]
  (let [env (atom e)
        structs (atom @ingest/structure-registry)]
    (binding [state/lean-env env
              a/ansatz-env env
              ingest/structure-registry structs
              a/structure-registry structs]
      (f))))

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
    (cond-> {:status :kernel-checked :theorems (count (:theorems o)) :axioms (:axioms o) :ms (:ms o)
             :charged-ms (:charged-ms o) :heartbeats (:heartbeats o)}
      (:assumes o) (assoc :assumes (:assumes o)))
    (cond-> {:status :not-checked :reason (:reason o)}
      (:detail o) (assoc :detail (:detail o))
      (:ms o) (assoc :ms (:ms o))
      (:charged-ms o) (assoc :charged-ms (:charged-ms o))
      (:heartbeats o) (assoc :heartbeats (:heartbeats o)))))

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

;; ── A model check's certificate ─────────────────────────────────────────────────────────

(defn- model-name [thm] (subs thm 0 (- (count thm) (count ".conforms"))))

(defn- law-statement
  "The statement of law theorem thm, its conformance (boundary/statement)."
  [thm]
  (let [[ps st] (b/statement (model-name thm))]
    (if (seq ps) (list 'forall ps st) st)))

(defn- blocks-pred
  "P, (fn [i :- Nat] ..), that a transition's law over block i of n holds, as each block
  law's theorem states it: the law's template (fn [n i] body), qualified, whose body at n
  and i each block law is, as the law (forall [n Int i Int] body) defined as the model
  G.chk<j>, its conformance at n and i."
  [spec-ns G j template n tenv]
  (let [[_ [pn pi] body] template
        fs (vec (law-fn (list 'forall [pn 'Int pi 'Int] body) tenv))
        _ (when-not (= 1 (count fs))
            (unsupported! :unsupported-form (str "a block law's template is read as " (count fs) " cases")))
        f (first fs)
        nm (str G ".chk" j)]
    (binding [callees/*source-override* (state-override (:state f) callees/*source-override*)]
      (b/define-modelled! nm (:params f) 'Bool (:fn f) spec-ns {:codecs (:codecs f)}))
    (let [[ps st] (b/statement nm)]
      (list 'fn '[i__n :- Nat] (walk/postwalk-replace {(nth ps 0) (list 'Int.ofNat n) (nth ps 3) '(Int.ofNat i__n)} st)))))

(defn- resolved-hyps
  "hyps of a certificate (certificate-of) with each law's theorems, thms a fn of a law's
  name: a transition's blocks as {:pred P :n n :theorems [..]}, any other law's theorems
  each {:theorem t :statement s}.  A template two obligations share (an action property's
  transition discharges its K_i and its O_i) is modelled once."
  [spec-ns G hyps thms tenv]
  (let [preds (volatile! {})
        pred (fn [j {:keys [template n]}]
               (or (get @preds [template n])
                   (let [p (blocks-pred spec-ns G j template n tenv)]
                     (vswap! preds assoc [template n] p)
                     p)))]
    (letfn [(part [j {:keys [laws blocks]}]
              (if blocks
                [{:pred (pred j blocks) :n (:n blocks)
                  :theorems (vec (mapcat thms (:laws blocks)))}]
                (for [l laws t (thms l)] {:theorem t :statement (law-statement t)})))]
      (vec (map-indexed (fn [j parts] (vec (mapcat #(part j %) parts))) hyps)))))

(defn- budgeted-status
  "build! run under opts' limits (writ.lean.reachable/budgeted!): its value with :status
  :kernel-checked, or {:status :not-checked :reason ..}, with its timing."
  [opts build!]
  (let [[max-beats timeout-ms] (config/limits opts)
        {:keys [value thrown limit ms charged-ms heartbeats]} (reach/budgeted! max-beats timeout-ms build!)
        timing {:ms ms :charged-ms charged-ms :heartbeats heartbeats}]
    (cond (not thrown) (merge value {:status :kernel-checked} timing)
          limit (merge {:status :not-checked :reason (if (= :heartbeats limit) :budget :timeout)
                        :detail (ex-message thrown)}
                       timing)
          :else (merge {:status :not-checked :reason (ex-message thrown)} timing))))

(defn- certificate-of
  "The kernel's check of model check certificate c ({:G :ps :ts :hyps}, hyps per obligation
  of G its parts: {:laws [name ..]} or {:blocks {:template (fn [n i] body) :n n :laws [name
  ..]}}, each block law the template's body at n and i), the laws' outcomes by name by-law:
  writ.lean.reachable/certificate! over the laws' theorems, under opts' limits.  {:status
  :kernel-checked :theorem :certificate :axioms ..} or {:status :not-checked :reason ..}."
  [spec-ns {:keys [G ps ts hyps kind whole?]} by-law tenv opts]
  ;; a law checked under an assumption (:assumes) is no theorem of what the certificate needs
  (let [thms (fn [l] (let [o (get by-law l)] (when (and (= :checked (:kernel o)) (not (:assumes o))) (mapv :name (:theorems o)))))
        missing (first (for [parts hyps {:keys [laws blocks]} parts l (concat laws (:laws blocks)) :when (nil? (thms l))] l))]
    (if missing
      {:status :not-checked :reason (str "the kernel did not check " missing)}
      (budgeted-status opts #(binding [*spec-ns* spec-ns
                                       callees/*find-source* find-source
                                       callees/*find-constant* find-constant
                                       a/*verbose* false]
                               (let [hyps (resolved-hyps spec-ns G hyps thms tenv)]
                                 (if (= :action kind)
                                   ((requiring-resolve 'writ.lean.action/certificate!) G ps ts whole? hyps)
                                   (reach/certificate! G ps ts hyps))))))))

(defn- law-outcome
  "The kernel's outcome of law (or lemma) result r (check-laws*): check-law's, or why it is not
  attempted."
  [spec-ns r tenv opts taken guards]
  (cond (out-of-scope-kind r guards) {:kernel :not-checked :reason :out-of-scope
                                      :detail (out-of-scope-kind r guards)}
        ;; a model check's certificate law is decided by evaluation
        (not (or (taken (:status r)) (and (:certificate r) (= :evaluated (:status r)))))
        (skipped (:status r) taken)
        :else (check-law spec-ns (:law r) (:prop r) tenv
                         (cond-> opts (keeps-requires? r) (assoc ::guards guards)))))

(defn- certificate-evidence
  "What the kernel evidence says of each certificate of cs (opts' ::certificates) the kernel
  checked (certs, by key), for writ.bundle.kernel to hold its theorems to: [{:invariant
  name, or :property name, :system :theorem :certificate :obligations}]."
  [cs certs]
  (vec (for [c cs
             :let [k (get certs (:key c))
                   action? (= :action (:kind c))]
             :when (= :kernel-checked (:status k))]
         {(if action? :property :invariant) (cond-> (:key c) action? second)
          :system (:system k) :theorem (:theorem k) :certificate (:certificate k)
          :obligations ((requiring-resolve 'writ.spec.model-check/obligation-parts) (:hyps c))})))

(defn- usable-lemma?
  "May lemma result r, of outcome o, be cited by the laws after it? Only when the kernel checked
  it, with no assumption (:assumes) and not in throw mode, and writ did not refute it: a lemma
  that failed, or was only tested, is no theorem."
  [r o]
  (boolean (and (:lemma r) (= :checked (:kernel o)) (not (:assumes o)) (not (:mode o))
                (not= :failed (:status r)))))

(def ^:private retried
  "The reasons a lemma not checked is tried again once another lemma is admitted."
  #{:script-failed :budget :timeout :open-record})

(defn- lemma-outcomes
  "{index outcome} of the lemmas among results, each admitted for the checks after it once
  the kernel checks it (writ.lean.clj-model.lemmas/admit!). A lemma may cite another, in any
  order: the ones not checked are tried again while another is admitted, so the outcome does
  not depend on the order the proof namespace states them in."
  [f results]
  (loop [pending (filterv #(:lemma (nth results %)) (range (count results))) done {}]
    (let [[done' left admitted]
          (reduce (fn [[d p n] i]
                    (let [r (nth results i)
                          o (f r)]
                      (if (usable-lemma? r o)
                        (do (lem/admit! (:law r) (:prop r) (:theorems o)) [(assoc d i o) p (inc n)])
                        [(assoc d i o) (cond-> p (retried (:reason o)) (conj i)) n])))
                  [done [] 0] pending)]
      (if (or (empty? left) (zero? admitted))
        done'
        (recur left done')))))

(defn- lemma-context
  "The check's lemma context (writ.lean.clj-model.lemmas/context), with the spec's signatures
  (opts ::anns, else read from the spec) qualified by its target; nil when it has no lemma."
  [spec-ns results opts]
  (when (some :lemma results)
    (lem/context (or (::anns opts)
                     (try (let [e ((requiring-resolve 'writ.spec.instrument/entry) spec-ns nil)]
                            (into {} (for [[f sig] (:anns e)] [(symbol (str (:target e)) (name f)) sig])))
                          (catch Throwable _ {})))
                 spec-ns)))

(defn- check-laws*
  "check-laws, in the session."
  [spec-ns results tenv opts]
  (ensure-session!)
  (forget-sources!)
  (let [taken (attempt-set opts)
        guards (requires-guards (if (contains? opts :writ.spec/components)
                                  (:writ.spec/components opts)
                                  (when (some keeps-requires? results) (components-of spec-ns))))
        outcome #(law-outcome spec-ns % tenv opts taken guards)
        outcomes (binding [lem/*context* (lemma-context spec-ns results opts)]
                   (let [ls (lemma-outcomes outcome results)]
                     (vec (map-indexed (fn [i r] (if (:lemma r) (get ls i) (outcome r))) results))))
        checked (keep-indexed (fn [i o] (when (and (= :checked (:kernel o)) (not (:lemma (nth results i))))
                                          (cond-> {:law (:law (nth results i)) :theorems (:theorems o)}
                                            (:assumes o) (assoc :assumes (:assumes o)))))
                              outcomes)
        ;; a model check's certificates, over the laws' theorems in this session
        by-law (into {} (map (fn [r o] [(:law r) o]) results outcomes))
        certs (into {} (for [c (::certificates opts)] [(:key c) (certificate-of spec-ns c by-law tenv opts)]))
        cert-names (for [[_ c] certs :when (= :kernel-checked (:status c)) n [(:theorem c) (:certificate c)]] n)
        cert-evidence (certificate-evidence (::certificates opts) certs)
        export (when (seq checked)
                 ((requiring-resolve 'writ.lean.export/export)
                  @state/lean-env @@(requiring-resolve 'writ.kernel.init-env/env)
                  (concat (mapcat #(map :name (:theorems %)) checked) cert-names)))]
    (cond-> {:results (mapv (fn [r o] (cond-> r o (assoc :kernel (kernel-entry o)))) results outcomes)
             :evidence (when export (cond-> {:export export :laws (vec checked)}
                                      (seq cert-evidence) (assoc :certificates cert-evidence)))}
      (seq certs) (assoc :certificates certs))))

(defn- shared-declaration?
  "Is ci a declaration every check shares, base-env's or lemma-env's, not one a check made
  for itself? collect-axioms keeps only these process-wide (writ.lean.core/*declaration-scope*):
  a check's own models and theorems go with it (writ-c7d.164)."
  [ci]
  (let [n (:name ci)]
    (boolean (or (identical? ci (some-> @base-env (env/lookup n)))
                 (identical? ci (some-> @lemma-env (env/lookup n)))))))

(defn check-laws
  "writ's law results of spec `spec-ns` (each with its qualified :prop and :status), each
   given a :kernel entry: {:status :kernel-checked …} or {:status :not-checked :reason k
   :detail s}. A proof namespace's lemmas (:lemma, taken first, in any order) that the kernel
   checks are cited by the laws after them (writ.lean.clj-model.lemmas): a law whose model
   calls a fn a lemma speaks of is tried first with the lemma's theorem; opts ::anns
   {qualified-fn {:params [T…] :ret T}} the fns' signatures, else the spec's. The laws writ proved and the ones it only tested are attempted (a
   failed, vacuous, closed or witnessed one is :not-attempted); opts :attempt :proved
   attempts only the proved ones (:not-proved for the rest). A tested law the kernel checks
   keeps writ's :status: the kernel's verdict is its :kernel entry alone. opts: :max-heartbeats
   and :timeout-ms per law (check-law's). Returns {:results … :evidence {:export s :laws […]}} (:evidence
   nil when no law was checked). Runs in a session of its own, from Init with the model and
   codecs installed, so its outcome is the same whatever ran before it; the first call
   admits Init (about a minute)."
  [spec-ns results tenv opts]
  ;; one check at a time, each in a session of its own that starts from the base, Init with
  ;; the model and codecs installed, and is dropped after it: no model, callee or install an
  ;; earlier check made, nor the names it took, can change this one's outcome or evidence, and
  ;; the process's session, where other builds commit meanwhile, is not touched.  The lemmas of
  ;; the model's ops depend on the model alone: they are made off the clock the first time a
  ;; check needs them, kept in lemma-env (proof/*shared*), and copied from there into a check's
  ;; env for the ops it uses, the same whichever check made them.  The base stays as built.
  (locking base-env
    (when-not @base-env (in-own-session nil build-session!))
    (in-own-session @base-env
                    #(binding [*names* (atom 0)
                               proof/*shared* lemma-env
                               a/*declaration-scope* (a/declaration-scope shared-declaration?)]
                       (check-laws* spec-ns results tenv opts)))))

(defn- coverage*
  "The kernel's counts over results: :checked, :tested-checked (of those, the ones writ
  only tested), :laws, and :not-checked by reason."
  [results]
  (let [ks (keep :kernel results)
        checked? #(= :kernel-checked (get-in % [:kernel :status]))]
    {:checked (count (filter #(= :kernel-checked (:status %)) ks))
     :tested-checked (count (filter #(and (checked? %) (not= :proved (:status %))) results))
     :laws (count ks)
     :not-checked (into (sorted-map) (frequencies (keep :reason ks)))}))

(defn coverage
  "The report's kernel summary of results: how many laws were kernel-checked, how many of
   those writ only tested (:tested-checked), and the others by reason; and the signed fns'
   totality laws apart, as writ's proof count has them, under :total (:fns for :laws)."
  [results]
  ;; a lemma counts toward no law (writ.spec/lemma)
  (let [{tot true rs false} (group-by #(boolean (:totality %)) (remove :lemma results))]
    (cond-> (coverage* rs)
      (some :kernel tot) (assoc :total (let [c (coverage* tot)]
                                         (-> c (dissoc :laws) (assoc :fns (:laws c))))))))
