(ns writ.lean.clj-model.translate
  "Translate the source of a plain Clojure function into the kernel model (writ.lean.clj-model):
   `(fn [x …] body)` becomes `(a/defn ^:lean f.clj [x :- CljM.V …] (Option CljM.V) …)` in
   A-normal form, where every call is an `Option.bind` and `none` (no claim) propagates.

   Special forms modelled: `if` (Clojure truthiness: `CljM.truthy`), `let*`, a single-form
   `do`, `quote`, `throw` (→ none; `thr` in throw mode, see Throw mode below), `loop*`/`recur`, `letfn*`, and `case` (intercepted before
   expansion: its `case*` is a hash dispatch; modelled as hashed-key equality tests,
   `CljM.caseIn`). Every other macro is expanded with `macroexpand-1` in the source namespace,
   so `when`, `cond`, `and`, `or`, `->`, `if-let`, `when-some`, `cond->`, `condp` … are faithful
   by construction. `let` and `fn` are intercepted before expansion; their patterns are expanded
   by `clojure.core/destructure` itself and checked (`destructure-bindings`: the keyword-argument
   conversion's Java interop becomes no claim). `loop` is expanded by `clojure.core/loop`.
   An `if` whose test is `(seq x)` is translated as `(if (empty? x) …)` with its branches
   swapped, and any other test, or argument of not or boolean, that calls seq is rewritten to
   a form of the same truthiness (writ.lean.clj-model.truthy): a `(seq x)` whose value is only
   tested, through and, or, when, cond, not and the ifs and lets they expand to, is `(not
   (empty? x))`. The model answers empty? for every string, seq only for one in the Basic
   Multilingual Plane.

   Functions are a second sort `CljM.V → … → Option CljM.V`, never a value: a fn literal, a
   let-bound function, a core function, `partial`, `comp`, `complement`, `constantly` or
   `juxt` may be called or passed to a modelled higher-order function (`map`, `reduce`,
   `update`, …), where it becomes a Lean lambda. A function anywhere else (returned, stored,
   compared) is refused (`:escaping-fn`). A value in function position (a keyword, map, set,
   vector, or a parameter) is invoked as Clojure does (`CljM.invoke`). A fn literal is inlined
   at each call: its arity is chosen per call, as Clojure does, and a variadic arity gets its
   extra arguments as a seq (or nil). A parameter given in `translate`'s :fn-params is of the
   function sort (a law's fn binder), called as such. A call of a sourced fn (`callees/
   inline-source`) that passes it a function inlines that fn's source, in its namespace, its
   parameters bound to the arguments (`inline-call`); a recursive one is refused.

   Recursion. A loop, a letfn, a fn literal that calls itself or uses `recur`, and a recursive
   top-level function are a GROUP with one member per arity, translated into one functional run
   by the fixpoint combinator `CljM.fix<k>` (writ.lean.clj-model): a call inside the group is
   `(self tag args…)`, an entry from outside is `(CljM.fix<k> F fuel tag args…)`. The fuel
   bounds the depth of nested calls; out of fuel is none. Default fuel (`default-fuel`):
   1 + the `CljM.weight` of the entry's arguments and of every value in scope + the magnitudes
   of the integer literals in the group's bodies; `^{:fuel form}` on the fn name (or on a
   loop's binding vector) replaces it with a Clojure form over the parameters.

   A var in value position that is a def of constant data (`(def rates {:a 1})`, its value
   loaded the data its source gives: callees/constant-of) is that value, a literal.

   Calls of functions outside clojure.core and clojure.string go through `:call-var`
   (default writ.lean.clj-model.callees/call-var): a function whose source it finds is modelled
   from that source, any other is refused (:no-source).

   Anything outside the model is refused with ex-info {:kind :clj/refused :reason r :form f},
   r from `refusal-reasons`.

   On Jolt. The macros are Jolt's own, expanded with Jolt's `macroexpand-1`, so their meaning is
   Jolt's by construction; the special forms they reach are the same (`if`, `let*`, `fn*`,
   `loop*`, `letfn*`, `do`, `quote`, `throw`). Where Jolt's expansions differ from the JVM's, the
   translator was checked against them: `let` destructures inline into `let*` (intercepted
   before expansion as before); `case` expands to `=` tests rather than `case*` (intercepted
   before expansion, its hashed-key model a sound reading of Jolt's `=` dispatch); a map
   pattern converts a seq argument with plain clojure.core (`apply hash-map`) rather than Java
   interop (`seq-to-map?` recognizes both shapes; either is no claim).

   Ported from Ansatz's src/ansatz/clj_model/translate.clj (Apache 2.0). See NOTICE."
  (:require [clojure.string :as str]
            [clojure.walk]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.comprehension :as comprehension]
            [writ.lean.clj-model.core-ops :as ops]
            [writ.lean.clj-model.hof :as hof]
            [writ.lean.clj-model.literal :as lit]
            [writ.lean.clj-model.truthy :as truthy]))

(def refusal-reasons
  "reason → what it means. A closed set: the model contract lists it."
  (sorted-map
   :interop "Java interop (`.method`, `Class.`, `Class/static`, `new`): no model of Java objects."
   :side-effect "An effect (printing, I/O, `def`): the model is pure."
   :mutable-state "Atoms, volatiles, `deref`, `set!`: the model has no state."
   :dynamic-var "A dynamic var or `var`: its value depends on the binding in force."
   :try-catch "`try`: catching would turn a no-claim into a value."
   :dispatch "Protocols, a multimethod not read as one fn from its namespace's source (writ.multi: methods elsewhere, a hierarchy, dispatch values that are not literals), and a raw `case*`: not modelled."
   :lazy-infinite "An infinite sequence (`iterate`, `cycle`, `range` without a bound). `(repeat x)` is modelled, though only `take` and `zipmap` read it."
   :regex "Regular expressions: not modelled."
   :eval "`eval` and reading code at runtime."
   :no-source "The function's source is not available: the law route reads a `defn` from its namespace's source file (a fn defined at the REPL, or in writ's own namespaces, has none); elsewhere define it with `defmodel` (writ.lean.clj-model.callees) or pass the fn form."
   :escaping-fn "A function stored in data, returned or compared: the model's values are data; functions are only called or passed to a modelled higher-order function."
   :higher-order "A higher-order function the model does not cover yet (`apply`, `mapcat` of several colls, a comparator for `sort`, a transducer other than map/filter/remove/keep)."
   :destructuring "A destructuring form Clojure itself rejects (a qualified local, an element after `&`), or one whose `clojure.core/destructure` expansion the model does not cover (the 1.13 `:select`/`:missing`/`:keys!` directives)."
   :multi-form-body "A body with several forms: the earlier forms only run for effects."
   :multi-arity "A function with several arities translated without a parameter count to pick one (`define-modelled!` picks it from the declared parameters)."
   :recursion "Recursion the model cannot express: `recur` outside a loop or a fn, a recursive function of more than 8 parameters, or a call to the modelled function being defined (name the fn literal, `(fn f [x] …)`, or use `recur`)."
   :unmodelled-fn "A call to a clojure.core or clojure.string function the model does not cover, or to another `clojure.*` library. Functions in other namespaces are modelled from their source."
   :unmodelled-form "A literal or form the model does not cover (char/BigInt/NaN literals, set or map literals with computed keys)."
   :primitive-hint "A primitive type hint (`^long`, `^int`, `^double`, … on a parameter, a local, an arglist or a defn name): arithmetic on a primitive throws or wraps where the model's boxed arithmetic promotes."))

(defn refuse! [reason form & [hint]]
  (assert (contains? refusal-reasons reason) reason)
  (throw (ex-info (str "Refused Clojure model translation (" (name reason) "): "
                       (get refusal-reasons reason) "\n  form: " (pr-str form))
                  (cond-> {:kind :clj/refused :reason reason :form form}
                    hint (assoc :hint hint)))))

(def ^:private primitive-tags
  '#{long int short byte double float char boolean longs ints shorts bytes doubles floats chars booleans})

(defn- primitive-tag? [x]
  (let [t (:tag (meta x))]
    (boolean (or (contains? primitive-tags t)
                 (and (string? t) (contains? primitive-tags (symbol t)))))))

(defn check-hints!
  "Refuse a primitive type hint anywhere in `form` (a symbol or a vector carrying one): on Jolt
   a `^long` parameter or local throws on overflow and a `^long` return hint wraps, where the
   model's boxed arithmetic promotes to a BigInt."
  [form]
  (doseq [x (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) form)]
    (when (and (or (symbol? x) (vector? x)) (primitive-tag? x))
      (refuse! :primitive-hint form (str "the hinted form: " (pr-str x)))))
  form)

;; ── The clojure.core models: writ.lean.clj-model.core-ops ───────────────────────────────

(def core-ops ops/core-ops)
(def string-ops ops/string-ops)

;; ── Literals ────────────────────────────────────────────────────────────────────────────

(defn- vctor [ct & args] (let [s (symbol (str "CljM.V." ct))] (if (seq args) (list* s args) s)))

(defn- chain-of [xs] (reduce (fn [acc x] (vctor 'vcons x acc)) (vctor 'vnil) (reverse xs)))

(defn- double-term [x]
  (cond (Double/isNaN x) '(Float.div 0.0 0.0)
        (Double/isInfinite x) (if (pos? x) '(Float.div 1.0 0.0) '(Float.neg (Float.div 1.0 0.0)))
        (str/starts-with? (str x) "-") (list 'Float.neg (- x))
        :else x))

(defn- check-literal-keys!
  "Refuse a map literal m with a NaN among its keys: Jolt compiles `{##NaN 1}` to a map whose
   value there is nil."
  [m]
  (when (some #(and (double? %) (Double/isNaN %)) (keys m))
    (refuse! :unmodelled-form m "a map literal with a NaN key")))

(defn literal
  "A constant Clojure value → the surface term of its `CljM.V`."
  [x]
  (cond
    (nil? x) (vctor 'vnil)
    (boolean? x) (vctor 'vbool x)
    (integer? x) (vctor 'vlong x)
    (double? x) (vctor 'vdouble (double-term x))
    (string? x) (vctor 'vstr x)
    (keyword? x) (if (m/round-trippable-kw? x) (vctor 'vkw (subs (str x) 1))
                     (refuse! :unmodelled-form x "keyword is not uniquely determined by (str x)"))
    (symbol? x) (if (m/round-trippable-sym? x) (vctor 'vsym (str x))
                    (refuse! :unmodelled-form x "symbol is not uniquely determined by (str x)"))
    (char? x) (if (m/valid-char? x) (vctor 'vchar (list 'Char.ofNat (long (int x))))
                  (refuse! :unmodelled-form x "character is not a Unicode scalar value"))
    (map-entry? x) (vctor 'vment (literal (key x)) (literal (val x)))
    (record? x) (refuse! :unmodelled-form x)
    (m/sorted-coll? x) (refuse! :unmodelled-form x "a sorted map or set")
    (map? x) (do (check-literal-keys! x)
                 (vctor (m/map-ctor x) (reduce (fn [acc [k v]] (vctor 'ventry (literal k) (literal v) acc))
                                               (vctor 'vnil) (reverse (seq x)))))
    (set? x) (vctor 'vset (chain-of (map literal x)))
    (vector? x) (vctor 'vvec (chain-of (map literal x)))
    (list? x) (vctor 'vlist (chain-of (map literal x)))
    (seq? x) (vctor 'vlseq true (chain-of (map literal x)))
    :else (refuse! :unmodelled-form x)))

(defn- constant? [x]
  (or (nil? x) (boolean? x) (integer? x) (string? x) (keyword? x) (double? x)))

;; ── Translation ─────────────────────────────────────────────────────────────────────────
;; `tr` returns a surface term of type `Option CljM.V`; `with-atom` gives the continuation a
;; term of type `CljM.V` (a local or a literal), binding non-atomic forms first (ANF).
;; Locals map a symbol to its V term, or to {::fn builder} (a function: builder takes argument
;; atoms to a term of type `Option CljM.V`); ::recur maps to the {::fn builder} `recur` calls.

(def ^:private ^:dynamic *ctx* nil)   ;; {:ns :foreign-name :counter (atom n) :call-var f :group-vars {var builder}}

(defn fresh
  "A fresh binder name (during a translation)."
  [base]
  (symbol (str "cv_" (str/replace (str base) #"[^A-Za-z0-9]" "_") "_" (swap! (:counter *ctx*) inc))))

(declare tr with-fn)

;; ── Throw mode ──────────────────────────────────────────────────────────────────────────
;; With :mode :throw in the context a form translates to a term of type `CljM.R` (ret v | thr
;; | nc, writ.lean.clj-model.throws) instead of `Option CljM.V`: binds are `CljM.R.bind`, an
;; op with a throw predicate is `if thrOp args then thr else R.lift (op args)`, one without
;; is `R.lift (op args)`, and a call Clojure answers by throwing (`throw`, an arity no fn
;; literal or defn has, `case` with no match) is `thr`. A function passed to a higher-order
;; op with a throw-mode twin (`r-hofs`) is a lambda answering `CljM.R`; a lazy op's twin is
;; softened (thr → nc) unless its result is realised in full (the :tail flag, `in-tail`: the
;; tail of `throws?`'s argument). A recursive group is translated in throw mode and run by
;; `CljM.rfix<k>`. A function passed to another higher-order op and a fuel form are
;; translated in the Option mode and lifted: a throw inside them is no claim.

(def throw-predicates
  "Model op → the predicate true where Jolt throws (writ.lean.clj-model.throws/predicates)."
  {"CljM.add" "CljM.thrNum2" "CljM.sub" "CljM.thrNum2" "CljM.mul" "CljM.thrNum2"
   "CljM.lt" "CljM.thrNum2" "CljM.le" "CljM.thrNum2" "CljM.gt" "CljM.thrNum2" "CljM.ge" "CljM.thrNum2"
   "CljM.inc" "CljM.thrNum1" "CljM.dec" "CljM.thrNum1" "CljM.neg" "CljM.thrNum1" "CljM.abs" "CljM.thrNum1"
   "CljM.zeroQ" "CljM.thrNum1" "CljM.posQ" "CljM.thrNum1" "CljM.negQ" "CljM.thrNum1"
   "CljM.count" "CljM.thrCount" "CljM.nth" "CljM.thrNth"
   ;; seq and the ops that seq their argument throw on a scalar, as count does
   "CljM.seq" "CljM.thrCount" "CljM.first" "CljM.thrCount" "CljM.rest" "CljM.thrCount"
   "CljM.next" "CljM.thrCount" "CljM.second" "CljM.thrCount" "CljM.last" "CljM.thrCount"
   "CljM.emptyQ" "CljM.thrCount" "CljM.vec" "CljM.thrCount" "CljM.set" "CljM.thrCount"
   "CljM.reverse" "CljM.thrCount" "CljM.distinct" "CljM.thrCount" "CljM.frequencies" "CljM.thrCount"
   "CljM.sort" "CljM.thrCount" "CljM.keys" "CljM.thrCount" "CljM.vals" "CljM.thrCount"
   "CljM.invoke" "CljM.thrInvoke" "CljM.invoke3" "CljM.thrInvoke3"})

(def r-hofs
  "Higher-order model op → its throw-mode twin, whose function arguments answer `CljM.R`
   (writ.lean.clj-model.throws), and whether it is lazy: a lazy op's twin answers as if its
   result is realised in full, so it is softened (thr → nc) unless it is (`in-tail`)."
  {"CljM.map" ["CljM.R.map" true] "CljM.filter" ["CljM.R.filter" true]
   "CljM.remove" ["CljM.R.remove" true] "CljM.keep" ["CljM.R.keep" true]
   "CljM.mapv" ["CljM.R.mapv" false] "CljM.filterv" ["CljM.R.filterv" false]
   "CljM.reduce" ["CljM.R.reduce" false] "CljM.reduce3" ["CljM.R.reduce3" false]
   "CljM.some" ["CljM.R.some" false] "CljM.every" ["CljM.R.every" false]
   "CljM.groupBy" ["CljM.R.groupBy" false]})

(def ^:private lazy-ops
  "Model ops with a throw predicate whose fn is lazy: the call returns, and the throw comes
   when its seq is realised, so it is softened (thr → nc) unless the result is (`in-tail`)."
  #{"CljM.distinct"})

(defn throw-mode?
  "Is the current translation in throw mode?"
  []
  (= :throw (:mode *ctx*)))

(defn in-option-mode
  "`(f)` translated in the Option mode (a callback, a recursive group, a fuel form)."
  [f]
  (if (throw-mode?) (binding [*ctx* (assoc *ctx* :mode :option)] (f)) (f)))

(defn lift-term
  "A term of type `Option CljM.V` as the current mode's result: itself, or `R.lift` of it."
  [t]
  (if (throw-mode?) (list 'CljM.R.lift t) t))

(defn- bind-op [] (if (throw-mode?) 'CljM.R.bind 'Option.bind))

(def ^:private none-term (list (symbol "@Option.none") 'CljM.V))

(defn no-claim
  "No claim: `none`, or `nc` in throw mode."
  []
  (if (throw-mode?) 'CljM.R.nc none-term))

(defn throws-term
  "Where Clojure throws: `none` (no claim), or `thr` in throw mode."
  []
  (if (throw-mode?) 'CljM.R.thr none-term))

(defn- op-app
  "The call of model op `k` (a name) on `atoms`, in the current mode."
  [k atoms]
  (let [call (list* (symbol k) atoms)]
    (if-let [p (and (throw-mode?) (get throw-predicates (str k)))]
      (list 'if (list* (symbol p) atoms) 'CljM.R.thr (list 'CljM.R.lift call))
      (lift-term call))))

(defn- fn-local? [x] (and (map? x) (or (contains? x ::fn) (contains? x ::hof-call))))

(defn- local-term
  "The V term of local `sym`; refuses a function used as a value."
  [locals sym form]
  (let [v (get locals sym)]
    (if (fn-local? v) (refuse! :escaping-fn form) v)))

(defn- atom-of [locals form]
  (cond (and (symbol? form) (contains? locals form)) (local-term locals form form)
        (constant? form) (literal form)))

(defn- with-atom [locals form k]
  (if-let [a (atom-of locals form)]
    (k a)
    (let [t (fresh "t")]
      (list (bind-op) (tr locals form) (list 'fn [t :- 'CljM.V] (k t))))))

(defn- with-atoms [locals forms k]
  (if (empty? forms) (k [])
      (with-atom locals (first forms)
        (fn [a] (with-atoms locals (rest forms) (fn [as] (k (cons a as))))))))

(defn- some-of [x] (list (if (throw-mode?) 'CljM.R.ret 'Option.some) x))

(defn- bind-result [x k]
  (let [t (fresh "r")] (list (bind-op) x (list 'fn [t :- 'CljM.V] (k t)))))

(defn- negated [x] (bind-result x (fn [r] (op-app "CljM.not" [r]))))

(defn- lam
  "The Lean lambda `fun x₁ … xₙ => builder [x₁ … xₙ]` (the model's function sort)."
  [builder n]
  (let [xs (vec (repeatedly n #(fresh "x")))]
    (list 'fn (vec (mapcat (fn [x] [x :- 'CljM.V]) xs)) (in-option-mode #(builder xs)))))

(defn- lam-r
  "Throw mode's Lean lambda `fun x₁ … xₙ => builder [x₁ … xₙ]` of type `V → … → CljM.R`."
  [builder n]
  (let [xs (vec (repeatedly n #(fresh "x")))]
    (list 'fn (vec (mapcat (fn [x] [x :- 'CljM.V]) xs)) (builder xs))))

(defn- invoker
  "A value called as a function (Clojure's IFn on keywords, symbols, maps, sets, vectors)."
  [f]
  (fn [as] (case (count as)
             1 (op-app "CljM.invoke" [f (first as)])
             2 (op-app "CljM.invoke3" [f (first as) (second as)])
             (throws-term))))   ;; no value takes 0 or 3+ arguments

(defn- chain-call
  "Clojure's (< x y & more): compare pairwise, false at the first failing pair."
  [kname atoms negate]
  (if (= 1 (count atoms))
    (some-of (literal (not negate)))
    (cond-> (reduce (fn [acc [x y]]
                      (bind-result acc (fn [r] (list 'if (list 'CljM.truthy r) (op-app kname [x y])
                                                     (some-of (literal false))))))
                    (op-app kname [(first atoms) (second atoms)])
                    (partition 2 1 (rest atoms)))
      negate negated)))

(defn- fold-call [op atoms]
  (reduce (fn [acc y] (bind-result acc (fn [r] (op-app op [r y]))))
          (op-app op [(first atoms) (second atoms)])
          (drop 2 atoms)))

(defn- in-tail
  "`(f)`, a call of `tr` on a tail of a form in tail position (an if branch, a let body, do's
   last form, a macro's expansion), with the tail flag `tail?` passed on to it. The flag is
   :tail in the context: set at throws?'s argument, read and cleared by `tr` on entry, so
   every other subform (a let init, an if test, an argument, a fn body) is translated with
   it clear. The position, not the form object, is what is realised in full: a macro may put
   one form object in a tail and a non-tail position."
  [tail? f]
  (if tail? (binding [*ctx* (assoc *ctx* :tail true)] (f)) (f)))

(defn- hof-call
  "The term of a call of the higher-order core function `hof` (the spec's arity) on `args`."
  [spec hof args builder forced?]
  (let [fn0 (fn [mode] (if-let [i (:fn0 hof)] [(mode #((builder (nth args i)) []))] []))
        parts (fn [lam-of] (map-indexed (fn [i d] (if-let [k (get (:fns hof) i)] (lam-of (builder d) k) (:a d))) args))]
    (if-let [[r lazy?] (and (throw-mode?) (get r-hofs (:op hof)))]
      (let [t (list* (symbol r) (into (fn0 (fn [f] (f))) (parts lam-r)))]
        (cond-> (if (and lazy? (not forced?)) (list 'CljM.R.soft t) t)
          (:negate spec) negated))
      (cond-> (lift-term (list* (symbol (:op hof)) (into (fn0 in-option-mode) (parts lam))))
        (:negate spec) negated))))

(defn- fold-op [spec n atoms]
  (case n
    0 (if (contains? spec :zero) (some-of (literal (:zero spec))) (no-claim))
    1 (op-app (:one spec) [(first atoms)])
    (fold-call (:fold spec) atoms)))

(defn- assoc-step [acc [k v]] (bind-result acc (fn [r] (op-app "CljM.assoc" [r k v]))))

(defn- assoc-op [n atoms]
  (if (or (< n 3) (even? n))
    (no-claim)
    (reduce assoc-step (op-app "CljM.assoc" [(nth atoms 0) (nth atoms 1) (nth atoms 2)]) (partition 2 (drop 3 atoms)))))

(defn- hash-map-op [n atoms]
  (let [empty-map (some-of (vctor 'vmap (vctor 'vnil)))]
    (cond (odd? n) (no-claim)
          (zero? n) empty-map
          :else (bind-result (reduce assoc-step empty-map (partition 2 atoms))
                             (fn [m] (op-app "CljM.hashMapOk" [m]))))))

(defn- by-arity
  "The term of a call by its arity `n`: `small` maps an arity to a thunk, `more` (or no claim)
   takes the rest."
  [n small more]
  (if-let [f (get small n)] (f) (if more (more) (no-claim))))

(defn- update-op [sym spec args builder]
  (if (< (count args) 3)
    (no-claim)
    (let [[m k f & more] args]
      (when (or (:f m) (:f k) (some :f more)) (refuse! :escaping-fn sym))
      (if (:update spec)
        (bind-result (op-app "CljM.get" [(:a m) (:a k)])
                     (fn [old] (bind-result ((builder f) (cons old (map :a more)))
                                            (fn [new] (op-app "CljM.assoc" [(:a m) (:a k) new])))))
        (lift-term (list 'CljM.updateIn (:a m) (:a k)
                         (lam (fn [[x]] ((builder f) (cons x (map :a more)))) 1)))))))

(defn- spec-op
  "The term of a call of a first-order core function with spec `spec` on `atoms`; `forced?`
   as `op-call`."
  [sym spec args atoms builder forced?]
  (let [n (count atoms)
        one #(some-of (first atoms))
        empty-vec #(some-of (vctor 'vvec (vctor 'vnil)))]
    (cond
      (:fold spec) (fold-op spec n atoms)
      (:chain spec) (if (zero? n) (no-claim) (chain-call (:chain spec) atoms (:negate spec)))
      (:assoc spec) (assoc-op n atoms)
      (:dissoc spec) (by-arity n {0 no-claim 1 one} #(fold-call "CljM.dissoc" atoms))
      (:args spec) (op-app (:args spec) [(chain-of atoms)])
      (:build spec) (some-of (vctor (symbol (:build spec)) (chain-of atoms)))
      (:hash-map spec) (hash-map-op n atoms)
      (:conj spec) (by-arity n {0 empty-vec 1 one} #(fold-call "CljM.conj1" atoms))
      ;; (disj x) is x, whatever it is
      (:disj spec) (by-arity n {0 no-claim 1 one} #(fold-call "CljM.disj1" atoms))
      (:range spec) (by-arity n {1 #(op-app "CljM.range" [(literal 0) (first atoms) (literal 1)])
                                 2 #(op-app "CljM.range" [(first atoms) (second atoms) (literal 1)])
                                 3 #(op-app "CljM.range" atoms)}
                              nil)
      (:into spec) (by-arity n {0 empty-vec 1 one 2 #(op-app "CljM.into" atoms)} nil)
      (or (:update spec) (:update-in spec)) (update-op sym spec args builder)
      :else (if-let [k (get (:fixed spec) n)]
              (cond->> (op-app k atoms)
                (and (throw-mode?) (lazy-ops k) (not forced?)) (list 'CljM.R.soft))
              (no-claim)))))   ;; another arity (some are transducers): no claim

(defn- op-call
  "The term of a call of a core function with spec `spec` on `args`: each {:a atom} (a value)
   or {:f builder} (a function). `forced?`: the result is realised in full (`in-tail`), so a
   lazy op's throw is a throw."
  [sym spec args & [forced?]]
  (let [hof (get-in spec [:hof (count args)])
        fn-pos (set (keys (:fns hof)))
        _ (doseq [[i d] (map-indexed vector args)]
            (when (and (:f d) (not (contains? fn-pos i)) (not (:update spec)) (not (:update-in spec)))
              (refuse! :escaping-fn sym)))
        atoms (mapv :a args)
        builder (fn [d] (or (:f d) (invoker (:a d))))]
    (cond
      (:call spec) ((:call spec) atoms)                    ;; a function outside clojure.core
      hof (hof-call spec hof args builder forced?)
      (:hof spec) (no-claim)                                ;; another arity (a transducer, or an arity error): no claim
      :else (spec-op sym spec args atoms builder forced?))))

(defn core-op-term
  "The model's term (of type `Option CljM.V`) of a call of clojure.core's `sym` on `args`, each
   {:a atom} (a `CljM.V` term) or {:f builder} (a function: builder takes argument atoms to a
   term of type `Option CljM.V`), as a translation of the call would have it; nil when the
   translator does not model `sym`. `counter` (an atom) numbers fresh binders.
   writ.lean.clj-model.rules states writ's rewrite rules with it, so a rule is a theorem about
   the same model the kernel route translates source into."
  [sym args counter]
  (when-let [spec (get core-ops sym)]
    (binding [*ctx* {:counter counter :mode :option}]
      (op-call sym spec args))))

;; ── Destructuring ───────────────────────────────────────────────────────────────────────
;; Patterns are expanded by the host's own `clojure.core/destructure` (called, not copied), and
;; its output is then checked binding by binding. Every init is either one of the source's own
;; forms (a value or an `:or` default), a local bound earlier in the expansion, or a read the
;; model covers: `seq`/`first`/`next`/`nth` (vector patterns), `get` (map patterns). The one
;; sub-form that is not plain clojure.core is a map pattern's conversion of a seq argument
;; (keyword arguments, Java interop since 1.11); it becomes `(if (seq? m) (throw nil) m)`: a
;; seq destructured as a map is no claim. Anything else the expansion contains (the 1.13
;; `:select`/`:missing`/`req!` directives, a future change of shape) is refused.

(defn- seq-to-map?
  "Is `init` destructure's conversion of a seq bound to `g` into a map: `(if (seq? g) <interop> g)`
   (1.11, 1.12), `(if (instance? clojure.lang.ISeq g) <interop> g)` (1.13), or Jolt's
   `(if (seq? g) (… (apply hash-map g) …) g)`? `g` is a local bound earlier in the expansion
   (the JVM rebinds it, Jolt binds the map to a fresh local). Returns `g`, or nil."
  [bound init]
  (and (seq? init) (= 'if (first init)) (= 4 (count init))
       (let [[_ test then else] init
             g else]
         (and (contains? bound g)
              (seq? test)
              (or (= test (list 'clojure.core/seq? g))
                  (= test (list 'clojure.core/instance? 'clojure.lang.ISeq g)))
              (seq? then)
              (let [forms (tree-seq coll? seq then)]
                (or (some #{'clojure.lang.PersistentArrayMap/createAsIfByAssoc 'clojure.core/seq-to-map-for-destructuring} forms)
                    ;; Jolt: (if (next g) (if (odd? (count g)) (merge (apply hash-map (butlast g)) (last g))
                    ;;                      (apply hash-map g)) (if (seq g) (first g) (hash-map)))
                    (some #(= % (list (quote clojure.core/apply) (quote clojure.core/hash-map) g)) forms)))
              g))))

(defn- generated-read?
  "Is `init` one of the reads destructure emits over a local `g` bound earlier in the expansion?"
  [bound init]
  (and (seq? init)
       (let [[head g & more] init]
         (and (contains? bound g)
              (case head
                (clojure.core/seq clojure.core/first clojure.core/next) (empty? more)
                clojure.core/nth (and (= 2 (count more)) (nat-int? (first more)) (nil? (second more)))
                clojure.core/get (<= 1 (count more) 2)
                false)))))

(defn- source-forms
  "The forms of a binding vector the expansion may embed as they are: the inits and every
   `:or` default (by identity)."
  [bv]
  (let [forms (java.util.IdentityHashMap.)]
    (letfn [(walk [b]
              (cond (vector? b) (run! walk b)
                    (map? b) (do (when (map? (:or b)) (run! #(.put forms % true) (vals (:or b))))
                                 (run! walk (keys (dissoc b :or :as)))
                                 (run! walk (filter coll? (vals (dissoc b :or :as)))))
                    :else nil))]
      (doseq [[b v] (partition 2 bv)] (.put forms v true) (walk b)))
    forms))

(defn- check-vector-patterns!
  "Refuse a vector pattern with more than one form after `&` (other than a trailing `:as x`).
   The JVM's destructure rejects `[a & b c]`; Jolt's accepts it (c binds the first of the
   rest), so the check is made here."
  [form pattern]
  (cond
    (vector? pattern)
    (let [[before after] (split-with #(not= '& %) pattern)
          after (vec after)]
      (when (seq after)
        (let [tail (subvec after 1)
              ok? (or (= 1 (count tail))
                      (and (= 3 (count tail)) (= :as (nth tail 1))))]
          (when-not ok?
            (refuse! :destructuring form "only :as can follow the & parameter"))))
      (doseq [p (concat before (rest after))] (check-vector-patterns! form p)))
    (map? pattern)
    (doseq [[k v] pattern :when (not (keyword? k))] (check-vector-patterns! form k))))

(defn destructure-bindings
  "A binding vector with patterns → plain symbol bindings over modelled functions: the
   expansion of `clojure.core/destructure`, its seq-to-map conversion as no claim."
  [form bv]
  (when-not (and (vector? bv) (even? (count bv))) (refuse! :unmodelled-form form))
  (doseq [p (take-nth 2 bv)] (check-vector-patterns! form p))
  (let [expanded (try (destructure bv)
                      (catch Exception e (refuse! :destructuring form (ex-message e))))
        own (source-forms bv)]
    (loop [out [] bound #{} pairs (partition 2 expanded)]
      (if-let [[s init] (first pairs)]
        (do (when-not (simple-symbol? s) (refuse! :destructuring form "a qualified local"))
            (let [init (cond (.containsKey own init) init
                             (and (symbol? init) (contains? bound init)) init
                             (generated-read? bound init) init
                             (seq-to-map? bound init) (let [g (seq-to-map? bound init)]
                                                        (list 'if (list 'clojure.core/seq? g) (with-meta '(throw nil) {::no-claim true}) g))
                             :else (refuse! :destructuring form
                                            (str "an expansion of clojure.core/destructure the model does not cover: "
                                                 (pr-str init))))]
              (recur (conj out s init) (conj bound s) (rest pairs))))
        out))))

(defn- single-body [form body]
  (cond (empty? body) nil
        (= 1 (count body)) (first body)
        :else (refuse! :multi-form-body form)))

(defn- resolve-var [sym]
  (try (ns-resolve (:ns *ctx*) sym) (catch Exception _ ::class)))

(defn- var-ns [v] (when (var? v) (str (:ns (meta v)))))

(defn- core-name
  "The clojure.core name a symbol resolves to in the source namespace (nil when it does not)."
  [locals sym]
  (when (and (symbol? sym) (not (contains? locals sym)))
    (let [v (resolve-var sym)]
      (when (= "clojure.core" (var-ns v)) (:name (meta v))))))

(defn- core-call
  "The spec of clojure.core's `nm`, or the refusal of a call of it."
  [nm form]
  (or (get core-ops nm)
      (when (ops/fn-makers nm) (refuse! :escaping-fn form))
      (when-let [r (ops/classified nm)] (refuse! r form))
      (refuse! :unmodelled-fn form)))

(defn- string-call
  "The spec of clojure.string's `nm`, or the refusal of a call of it."
  [nm form]
  (or (get string-ops nm)
      (when (#{'split 'split-lines 'replace 'replace-first 're-quote-replacement} nm)
        (refuse! :regex form))
      (refuse! :unmodelled-fn form)))

(defn- class-of?
  "Does `sym`, resolved to `v`, name a class or a static member of one?"
  [sym v]
  (or (= ::class v)
      (class? v)
      (and (namespace sym) (nil? v)
           (try (class? (ns-resolve (:ns *ctx*) (symbol (namespace sym)))) (catch Exception _ false)))))

(defn- writ-call
  "The spec of a call of one of writ's own fns the model has, or nil."
  [v form]
  (let [vns (var-ns v) nm (:name (meta v))]
    (cond
      ;; writ's own record-of? (writ.spec), on a record named by a literal string
      (and (= "writ.spec" vns) (= 'record-of? nm))
      {:call (fn [atoms]
               (let [[x r] atoms]
                 (if (and (= 2 (count atoms)) (seq? r) (= 'CljM.V.vstr (first r)) (string? (second r)))
                   (op-app "CljM.recordOfQ" [x (second r)])
                   (refuse! :unmodelled-fn form))))}
      ;; the model checker's membership test (writ.spec.model-states/same?): `=`, modelled
      ;; with its structural fast path, CljM.eqS
      (and (= "writ.spec.model-states" vns) (= 'same? nm))
      {:fixed {2 "CljM.eqS"}}
      ;; writ.spec/same: = with a NaN the same as a NaN, at any depth (CljM.sameV), the
      ;; same term answered at once (CljM.sameS)
      (and (= 'same nm) (#{"writ.spec" "writ.spec.surface" "writ.prove.term"} vns))
      {:fixed {2 "CljM.sameS"}})))

(defn- var-call
  "The spec of a call of var `v`, or its refusal."
  [v form]
  (cond
    ;; a var of a value-only recursive group being translated: its arities in the group are
    ;; calls inside it, any other arity a call of its own model
    (fn? (get (:group-vars *ctx*) v))
    (let [g (get (:group-vars *ctx*) v)
          call-var (or (:call-var *ctx*) (requiring-resolve 'writ.lean.clj-model.callees/call-var))]
      {:call (fn [atoms] (or (g atoms) ((call-var v form) atoms)))})
    (.isDynamic ^clojure.lang.Var v) (refuse! :dynamic-var form)
    ;; a closed multimethod whose source the callees read as one fn (writ.multi) is modelled
    ;; from that source
    (and (instance? clojure.lang.MultiFn @v)
         (not ((requiring-resolve 'writ.lean.clj-model.callees/inline-source) v)))
    (refuse! :dispatch form)
    (:protocol (meta v)) (refuse! :dispatch form)
    (writ-call v form) (writ-call v form)
    (= (var-ns v) "clojure.core") (core-call (:name (meta v)) form)
    (= (var-ns v) "clojure.string") (string-call (:name (meta v)) form)
    (:macro (meta v)) (refuse! :unmodelled-form form)
    :else {:call ((or (:call-var *ctx*) (requiring-resolve 'writ.lean.clj-model.callees/call-var)) v form)}))

(defn resolve-host-member
  "Resolve symbol `sym` in namespace `nsp` to `[fq-class-name member-name]`, or nil.
   Normal Clojure var and namespace-alias resolution runs BEFORE host resolution."
  [nsp sym]
  (when (and (symbol? sym) (namespace sym) (not (special-symbol? sym)))
    (let [ns-sym (symbol (namespace sym))
          v (try (ns-resolve nsp sym) (catch Exception _ nil))]
      (when (and (not (var? v)) (not (contains? (ns-aliases nsp) ns-sym)))
        (let [cls (try (ns-resolve nsp ns-sym) (catch Exception _ nil))]
          (when (class? cls) [(.getName ^Class cls) (name sym)]))))))

(defn referenced-host-keys
  "Sorted assumed host keys (`[fq-class-name member-name]`) in `host-key-set` referenced by
   `form` in `ns-sym` or any callee reachable via `find-src` (vars resolved before hosts)."
  [ns-sym form host-key-set find-src]
  (when (seq host-key-set)
    (let [found (volatile! #{}) seen (volatile! #{})]
      (letfn [(walk-form [cur-ns f]
                (let [nsp (the-ns cur-ns)]
                  (doseq [x (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) f)
                          :when (and (symbol? x) (not (special-symbol? x)))]
                    (let [v (try (ns-resolve nsp x) (catch Exception _ nil))]
                      (if (var? v)
                        (when (and (not (#{'clojure.core 'clojure.string} (ns-name (:ns (meta v)))))
                                   (not (@seen v)))
                          (vswap! seen conj v)
                          (when-let [s (find-src v)] (walk-form (:ns s) (:form s))))
                        (when-let [k (resolve-host-member nsp x)]
                          (when (contains? host-key-set k) (vswap! found conj k))))))))]
        (walk-form ns-sym form)
        (vec (sort @found))))))

(defn- assumed-host-call
  "When `sym` names an assumed host member (`:assumed-hosts`, keyed by `[fq-class member]`),
   its call spec invoking its universally quantified fn parameter; else nil."
  [sym]
  (when-let [hosts (:assumed-hosts *ctx*)]
    (when-let [h (some-> (resolve-host-member (:ns *ctx*) sym) hosts)]
      {:call (fn [atoms] (if (= (:arity h) (count atoms))
                           (lift-term (list* (:binder h) atoms))
                           (no-claim)))})))

(defn- resolve-call [_locals sym form]
  (cond
    (= sym (:foreign-name *ctx*)) (refuse! :recursion form)
    (or (str/starts-with? (name sym) ".") (and (str/ends-with? (name sym) ".") (not= sym '.)))
    (refuse! :interop form)
    :else (let [v (resolve-var sym)]
            (if (var? v)
              (var-call v form)
              (or (assumed-host-call sym)
                  (cond (class-of? sym v) (refuse! :interop form)
                        (nil? v) (refuse! :unmodelled-fn form)
                        :else (var-call v form)))))))

(def ^:private intercepted '#{let fn loop letfn case for})

(defn- core-macro-name
  "`clojure.core/let` (as macroexpansions spell it) → `let`, for the macros intercepted
   before expansion; any other head unchanged."
  [head]
  (if (special-symbol? head)
    head
    (let [v (try (ns-resolve (:ns *ctx*) head) (catch Exception _ nil))]
      (if (and (var? v) (= "clojure.core" (str (:ns (meta v)))) (intercepted (:name (meta v))))
        (:name (meta v))
        head))))

(defn- class-qualified? [sym]
  (and (namespace sym)
       (try (class? (ns-resolve (:ns *ctx*) (symbol (namespace sym)))) (catch Exception _ false))))

;; ── Functions ───────────────────────────────────────────────────────────────────────────

(defn- fn-literal? [locals form]
  (and (seq? form) (symbol? (first form)) (not (contains? locals (first form)))
       (#{'fn* 'fn} (core-macro-name (first form)))))

(defn fn-form?
  "Is `form` a function (rather than a value) in the model's two sorts? A fn literal, a
   function-valued local, a call of a function maker (`partial` …), or a core function."
  [locals form]
  (cond
    (symbol? form) (if (contains? locals form)
                     (fn-local? (get locals form))
                     (let [v (resolve-var form)]
                       (and (var? v) (not (:macro (meta v))) (fn? @v))))
    (seq? form) (or (fn-literal? locals form)
                    (contains? ops/fn-makers (core-name locals (first form))))
    :else false))

(defn- parse-arity
  "`([params] body…)` → {:params [sym …] :rest sym-or-nil :body form}."
  [form [params & body]]
  (when-not (vector? params) (refuse! :unmodelled-form form))
  (let [[fixed [amp rest-pat & extra]] (split-with #(not= '& %) params)
        _ (when (or (some #{'&} fixed) (and amp (or (nil? rest-pat) (seq extra)))) (refuse! :unmodelled-form form))
        ;; a pattern parameter is a fresh symbol destructured by a let around the body (as fn does)
        named (fn [p] (if (symbol? p) [p nil] (let [g (gensym "param__")] [g [p g]])))
        fixed (map named fixed)
        rest (when amp (named rest-pat))
        pats (vec (mapcat second (cond-> (vec fixed) rest (conj rest))))
        body (single-body form body)]
    {:params (mapv first fixed) :rest (first rest)
     :body (if (seq pats) (list 'clojure.core/let pats body) body)}))

(defn parse-fn
  "`(fn name? [params] body)` or `(fn name? ([params] body) …)` → {:self name :arities […]}."
  [form]
  (when-not (and (seq? form) (#{'fn 'fn* 'clojure.core/fn} (first form)))
    (refuse! :unmodelled-form form "the model translates a (fn [x …] body)"))
  (check-hints! form)
  (let [[_ & more] form
        self (when (symbol? (first more)) (first more))
        more (if self (rest more) more)
        arities (if (vector? (first more)) [more] more)]
    {:self self :arities (mapv #(parse-arity form %) arities)}))

(defn- rest-term
  "The value of a variadic parameter: nil, or the extra arguments as a seq."
  [extras]
  (if (empty? extras) (vctor 'vnil) (vctor 'vlseq true (chain-of extras))))

(defn- bind-params [locals {:keys [params rest]} atoms]
  (cond-> (merge locals (zipmap params atoms))
    rest (assoc rest (rest-term (drop (count params) atoms)))))

(declare local-group recursive? group-functional*)

(defn- literal-builder
  "The builder of a fn literal: inlined at each call, closing over `locals`; a recursive one is
   a group entered at each call."
  [locals form]
  (let [{:keys [self arities] :as parsed} (parse-fn form)]
    (if (recursive? parsed)
      (let [nm (or self (gensym "fn"))]
        (get (:builders (local-group locals [{:name nm :arities arities :fuel (:fuel (meta self))}])) nm))
      (let [locals (dissoc locals ::recur)]
        (fn [atoms]
          (if-let [ar (hof/pick-arity arities (count atoms))]
            (tr (bind-params locals ar atoms) (:body ar))
            (throws-term)))))))

(defn- core-builder [locals sym form]
  (let [spec (resolve-call locals sym form)]
    (fn [atoms] (op-call sym spec (mapv (fn [a] {:a a}) atoms)))))

(defn- with-fns [locals forms k]
  (if (empty? forms) (k [])
      (with-fn locals (first forms)
        (fn [b] (with-fns locals (rest forms) (fn [bs] (k (cons b bs))))))))

(defn- maker
  "A function built by partial / comp / complement / constantly / juxt."
  [locals mname [_ & args :as form] k]
  (case mname
    partial (if (empty? args) (refuse! :unmodelled-form form)
                (with-fn locals (first args)
                  (fn [f] (with-atoms locals (rest args)
                            (fn [as] (k (fn [atoms] (f (concat as atoms)))))))))
    comp (with-fns locals args
           (fn [fs]
             (k (if (empty? fs)
                  (fn [atoms] (if (= 1 (count atoms)) (some-of (first atoms)) (no-claim)))
                  (fn [atoms]
                    (reduce (fn [acc g] (bind-result acc (fn [r] (g [r]))))
                            ((last fs) atoms) (rest (reverse fs))))))))
    complement (if (not= 1 (count args)) (refuse! :unmodelled-form form)
                   (with-fn locals (first args) (fn [f] (k (fn [atoms] (negated (f atoms)))))))
    constantly (if (not= 1 (count args)) (refuse! :unmodelled-form form)
                   (with-atom locals (first args) (fn [x] (k (fn [_] (some-of x))))))
    juxt (if (empty? args) (refuse! :unmodelled-form form)
             (with-fns locals args
               (fn [fs]
                 (k (fn [atoms]
                      (letfn [(go [fs acc]
                                  (if (empty? fs)
                                    (some-of (vctor 'vvec (chain-of acc)))
                                    (bind-result ((first fs) atoms) (fn [r] (go (rest fs) (conj acc r))))))]
                        (go fs [])))))))))

(defn- with-fn
  "Give `k` the builder of `form` in function position: a function, or a value invoked as one."
  [locals form k]
  (cond
    (and (symbol? form) (contains? locals form))
    (let [v (get locals form)]
      (cond (and (map? v) (contains? v ::hof-call))
            (refuse! :recursion form "a recursive fn taking a function parameter used as a value")
            (fn-local? v) (k (::fn v))
            :else (k (invoker v))))
    (and (symbol? form) (fn-form? locals form)) (k (core-builder locals form form))
    (fn-literal? locals form) (k (literal-builder locals form))
    (and (seq? form) (contains? ops/fn-makers (core-name locals (first form))))
    (maker locals (core-name locals (first form)) form k)
    :else (with-atom locals form (fn [a] (k (invoker a))))))

;; ── Forms ───────────────────────────────────────────────────────────────────────────────

(defn- let-bindings
  "Bind `bindings` (plain symbols) in order, as let* does, then `(k locals)`."
  [locals bindings k]
  (letfn [(go [locals pairs]
              (if (empty? pairs)
                (k locals)
                (let [[sym init] (first pairs)]
                  (when (primitive-tag? sym) (refuse! :primitive-hint sym))
                  (if (fn-form? locals init)
                    (with-fn locals init (fn [b] (go (assoc locals sym {::fn b}) (rest pairs))))
                    (if-let [a (atom-of locals init)]
                      (go (assoc locals sym a) (rest pairs))
                      (let [x (fresh sym)]
                        (list (bind-op) (tr locals init)
                              (list 'fn [x :- 'CljM.V] (go (assoc locals sym x) (rest pairs))))))))))]
    (go locals (partition 2 bindings))))

(defn- tr-let [locals form bindings body tail?]
  (let [body (single-body form body)]
    (let-bindings locals (destructure-bindings form bindings) (fn [l] (in-tail tail? #(tr l body))))))

(defn- throws-q?
  "Does `head` name writ's `throws?` (writ.spec/throws?)?"
  [head]
  (let [v (try (ns-resolve (:ns *ctx*) head) (catch Exception _ nil))]
    (and (var? v) (= "writ.spec" (var-ns v)) (= 'throws? (:name (meta v))))))

(defn- tr-throw
  "Throw mode's `(throw x)`: x is evaluated, then `thr`, unless what is thrown may be a writ
   error (writ's `throws?` rethrows an ex-info whose data has :writ/error): `(ex-info msg data
   cause?)` with data a map literal without that key is `thr`; with other data, `thr` where
   `(get data :writ/error)` is falsy, no claim where it is truthy. Any other x is a model
   value (no exception), which Jolt throws as it is."
  [locals x]
  (if (and (seq? x) (= 'ex-info (core-name locals (first x))) (<= 3 (count x) 4))
    (let [[_ msg data & cause] x]
      (with-atoms locals (list* msg data cause)
        (fn [[_ d]]
          (if (and (map? data) (every? constant? (keys data)) (not (contains? data :writ/error)))
            'CljM.R.thr
            (bind-result (op-app "CljM.get" [d (literal :writ/error)])
                         (fn [w] (list 'if (list 'CljM.truthy w) 'CljM.R.nc 'CljM.R.thr)))))))
    (with-atom locals x (fn [_] 'CljM.R.thr))))

(defn- tr-case
  "`(case e test result … default?)`: hashed-key equality against the literal tests (a list
   groups alternatives); no match and no default is none (Clojure throws)."
  [locals form [e & clauses]]
  (let [default? (odd? (count clauses))
        pairs (partition 2 clauses)]
    (with-atom locals e
      (fn [x]
        (reduce (fn [else [test result]]
                  (let [alts (if (seq? test) test [test])]
                    (bind-result (op-app "CljM.caseIn" [x (chain-of (map literal alts))])
                                 (fn [q] (list 'if (list 'CljM.truthy q) (tr locals result) else)))))
                (if default? (tr locals (last clauses)) (throws-term))
                (reverse pairs))))))

;; ── Recursion ───────────────────────────────────────────────────────────────────────────
;; A group's members are arities {:params [sym …] :rest sym-or-nil :body form}, plus :idx (the
;; member tag), :fuel (a user fuel form, or nil) and :ns (the namespace its body reads in, for
;; defmodel groups). The group's functional binds `self`, `tag` and k value parameters
;; (k = the most any member takes); member i reads the first ones.

(defn- refers?
  "Does `sym` occur in `form` (outside quote)?"
  [form sym]
  (cond (= form sym) true
        (and (seq? form) (= 'quote (first form))) false
        (map? form) (boolean (some #(refers? % sym) (mapcat identity form)))
        (coll? form) (boolean (some #(refers? % sym) form))
        :else false))

(def ^:private recur-targets
  '#{fn fn* loop loop* letfn letfn* clojure.core/fn clojure.core/loop clojure.core/letfn})

(defn- recurs?
  "Does `form` contain a `recur` aimed at the enclosing fn arity or loop (not one inside a
   nested fn, loop or letfn)?"
  [form]
  (cond (seq? form) (let [h (first form)]
                      (cond (= 'recur h) true
                            (or (= 'quote h) (recur-targets h)) false
                            :else (boolean (some recurs? form))))
        (map? form) (boolean (some recurs? (mapcat identity form)))
        (coll? form) (boolean (some recurs? form))
        :else false))

(defn recursive?
  "Does a parsed fn ({:self :arities}) call itself by name or `recur`?"
  [{:keys [self arities]}]
  (boolean (some (fn [{:keys [body]}] (or (and self (refers? body self)) (recurs? body))) arities)))

(defn int-weight
  "The magnitudes of the integer literals in `forms` (outside quote), at most Long/MAX_VALUE: a
   bound like the 10 of `(< i 10)` that no argument carries."
  [forms]
  (letfn [(walk [x] (cond (and (seq? x) (= 'quote (first x))) 0
                          (map? x) (reduce +' 0 (map walk (mapcat identity x)))
                          (coll? x) (reduce +' 0 (map walk x))
                          (instance? Long x) (if (= Long/MIN_VALUE x) Long/MAX_VALUE (Math/abs (long x)))
                          :else 0))]
    (long (min Long/MAX_VALUE (walk forms)))))

(defn- scope-values
  "The values bound in `locals` (functions apart)."
  [locals]
  (keep (fn [[k v]] (when (and (symbol? k) (not (fn-local? v))) v)) locals))

(defn default-fuel
  "The default fuel of a group entry: 1 + the `CljM.weight` of `atoms` + `lits`, spelled
   `((lits + w₁) + … + wₙ) + 1`. The literal magnitude goes leftmost: `Nat.add` recurses on its
   right operand, so whnf of the fuel exposes the successors of the weights only until one is
   stuck on unknown data, never the literal's. A definitional-equality check between two
   spellings of the same entry (simp's proof endpoints) unfolds `CljM.fix<k>` once per exposed
   successor, copying the functional each time; with the literal on the right, `(= 7 x)` in a
   loop cost 4^7 unfoldings and ran out of memory."
  [atoms lits]
  (let [terms (cond->> (mapv #(list 'CljM.weight %) (distinct atoms)) (pos? lits) (cons lits))]
    (list '+ (if (seq terms) (reduce #(list '+ %1 %2) terms) 0) 1)))

(defn all-params
  "An arity's parameters, the rest parameter last."
  [{:keys [params rest]}]
  (cond-> (vec params) rest (conj rest)))

(defn- padded [k atoms] (concat atoms (repeat (- k (count atoms)) (vctor 'vnil))))

(defn- packed
  "A member's arguments for a call with `atoms`: the fixed ones, then the extra ones as its rest."
  [{:keys [params rest]} atoms]
  (cond-> (vec (take (count params) atoms)) rest (conj (rest-term (drop (count params) atoms)))))

(defn- hof-ops []
  {:inline-source (requiring-resolve 'writ.lean.clj-model.callees/inline-source)
   :parse-fn parse-fn :recurs? recurs? :intercepted intercepted :refuse! refuse!
   :fn-form? fn-form? :with-fn with-fn :with-atom with-atom
   :all-params all-params :rest-term rest-term :throws-term throws-term})

(defn dispatch-call
  "The builder of a call of the function whose arities are the members `ms`: Clojure picks
   the arity by the number of arguments (none when none takes them: Clojure throws), then
   `(call member packed-atoms)`."
  [ms call]
  (fn [atoms] (if-let [m (hof/pick-arity ms (count atoms))] (call m (packed m atoms)) (throws-term))))

(defn index-members
  "`fns` [{:name :arities :fuel :ns}] → {:members [arity + :idx :ar-idx :fuel :ns …] :names {name [idx …]}}."
  [fns]
  (reduce (fn [acc {:keys [name arities fuel ns]}]
            (let [i (count (:members acc))]
              (-> acc
                  (update :members into (map-indexed (fn [j ar]
                                                       (assoc ar :idx (+ i j)
                                                              :ar-idx (get ar :ar-idx j)
                                                              :fuel fuel :ns ns))
                                                     arities))
                  (cond-> name (assoc-in [:names name] (vec (range i (+ i (count arities)))))))))
          {:members [] :names {}} fns))

(defn group-functional
  "Translate the members of a recursive group under `locals`. `names` {local-name [idx …]} and
   `vars` {var {:idxs [idx …] :arities [arity …]}} are how its bodies call the group. Returns
   {:k k :binders [self tag x…] :body term}: the functional's parameters (self : Nat → V^k →
   Option V, tag : Nat, x… : V) and its body, which dispatches on the tag. In throw mode the
   members answer `CljM.R` (self : Nat → V^k → CljM.R), run by `CljM.rfix<k>`."
  [locals members names vars]
  (group-functional* locals members names vars))

(defn- group-functional* [locals members names vars]
  (let [k (max 1 (apply max (map (comp count hof/val-params) members)))
        _ (when (> k m/max-fix-arity)
            (refuse! :recursion (:body (first members)) (str "a recursive function of more than " m/max-fix-arity " parameters")))
        self (fresh "self") tag (fresh "tag") xs (vec (repeatedly k #(fresh "x")))
        call (fn [mb atoms] (list* self (:idx mb) (padded k atoms)))
        ops (hof-ops)
        name-entry (fn [idxs]
                     (let [ms (mapv members idxs)]
                       (if (some (comp seq :fn-params) ms)
                         {::hof-call (hof/group-handler ops ms ms call false)}
                         {::fn (dispatch-call ms call)})))
        ;; a var's arities in the group: select from its complete declaration first, so a call
        ;; of an arity outside the group returns nil and is modelled apart (var-call / inline-call)
        var-entry (fn [{:keys [idxs arities]}]
                    (let [ms (mapv members idxs)]
                      (if (some (comp seq :fn-params) ms)
                        {::hof-call (hof/group-handler ops ms arities call true)}
                        (fn [atoms]
                          (when-let [ar-idx (hof/pick-arity-index arities (count atoms))]
                            (when-let [m (first (filter #(= ar-idx (:ar-idx %)) ms))]
                              (call m (packed m atoms))))))))
        outer (merge locals (update-vals names name-entry))
        gvars (update-vals vars var-entry)
        body (fn [mb]
               (let [vps (hof/val-params mb)
                     fn-ls (into {} (for [[i b] (:fn-params mb)] [(nth (:params mb) i) {::fn b}]))
                     recur-entry (if (seq (:fn-params mb))
                                   {::hof-call (hof/recur-handler ops mb call)}
                                   {::fn (fn [atoms]
                                           (when (not= (count atoms) (count vps))
                                             (refuse! :unmodelled-form (:body mb) "recur with the wrong number of arguments"))
                                           (call mb atoms))})
                     locals (assoc (merge outer fn-ls (zipmap vps xs)) ::recur recur-entry)]
                 (binding [*ctx* (cond-> (update *ctx* :group-vars merge gvars)
                                   (:ns mb) (assoc :ns (the-ns (:ns mb))))]
                   (tr locals (:body mb)))))]
    {:k k
     :binders (into [self :- (if (throw-mode?) (m/fix-type k 'CljM.R) (m/fix-type k)) tag :- 'Nat]
                    (mapcat (fn [x] [x :- 'CljM.V]) xs))
     :body (reduce (fn [else mb] (list 'if (list '== tag (:idx mb)) (body mb) else))
                   (body (peek members)) (rseq (pop members)))}))

(defn fix-entry
  "The term entering member `mb` of a group with functional `F` (k parameters) on `atoms`:
   `CljM.fix<k>`, or `CljM.rfix<k>` for a group translated in throw mode (`throw?`)."
  [F k mb fuel atoms & [throw?]]
  (list* (symbol (str (if throw? "CljM.rfix" "CljM.fix") k)) F fuel (:idx mb) (padded k atoms)))

(defn user-fuel
  "A member's user `:fuel` (a natural number, or a Clojure form over its parameters, bound to
   `atoms`) as a Nat term, or nil."
  [locals mb atoms]
  (when-some [f (:fuel mb)]
    (if (nat-int? f)
      f
      (let [fn-ls (into {} (for [[i b] (:fn-params mb)] [(nth (:params mb) i) {::fn b}]))]
        (list 'CljM.toFuel (in-option-mode #(tr (merge locals fn-ls (zipmap (hof/val-params mb) atoms)) f)))))))

(defn- local-group
  "A recursive group in a body (a loop, a letfn, a recursive fn literal, or an inlined HOF
   recursive SCC): `fns` [{:name :arities :fuel :ns}]. Returns {:members [...] :builders {name
   builder} :enter (fn [member atoms])}: each call is an entry whose fuel is computed from its
   arguments and the values in scope."
  ([locals fns] (local-group locals fns {}))
  ([locals fns vars]
   (let [{:keys [members names]} (index-members fns)
         throw? (throw-mode?)
         {:keys [k binders body]} (group-functional locals members names vars)
         F (list 'fn binders body)
         lits (int-weight (map :body members))
         ;; entered in the mode the group was translated in, the answer read in the caller's
         enter (fn [mb atoms]
                 (let [t (fix-entry F k mb (or (user-fuel locals mb atoms)
                                               (default-fuel (concat atoms (scope-values locals)) lits))
                                    atoms throw?)]
                   (cond (= throw? (throw-mode?)) t
                         throw? (list 'CljM.R.toOpt t)
                         :else (lift-term t))))]
     {:members members
      :enter enter
      :builders (update-vals names (fn [is] (dispatch-call (mapv members is) enter)))})))

(defn- tr-loop
  "`(loop* [x init …] body)`: the inits bind like let*; a body with `recur` is a one-member
   group entered with them (a body without is a let)."
  [locals form bvec body]
  (let [body (single-body form body)
        syms (take-nth 2 bvec)]
    (when-not (and (vector? bvec) (even? (count bvec)) (every? simple-symbol? syms)) (refuse! :unmodelled-form form))
    (if-not (recurs? body)
      (let-bindings locals bvec #(tr % body))
      (let-bindings locals bvec
                    (fn [inner]
                      (let [{:keys [enter members]} (local-group locals [{:name (gensym "loop") :fuel (:fuel (meta bvec))
                                                                          :arities [{:params (vec syms) :body body}]}])]
                        (enter (first members) (mapv #(local-term inner % form) syms))))))))

(defn- expand-loop
  "`(loop [pattern init …] body…)` expanded by the host's `clojure.core/loop` macro: with
   patterns, `(let [g init …] (loop* [g g …] (let [pattern g …] body…)))`, whose lets the
   translator destructures. The binding vector's metadata (`^{:fuel …}`) moves to the loop*."
  [[_ bvec :as form]]
  (when-not (and (vector? bvec) (even? (count bvec))) (refuse! :unmodelled-form form))
  (let [m (binding [*ns* (:ns *ctx*)] (macroexpand-1 form))]
    (cond
      (and (seq? m) (= 'loop* (first m))) m
      (and (seq? m) (= 3 (count m)) (#{'let 'clojure.core/let} (first m))
           (let [inner (nth m 2)] (and (seq? inner) (= 'loop* (first inner)) (vector? (second inner)))))
      (let [[l bfs [lp gv & body]] m]
        (list l bfs (list* lp (with-meta gv (merge (meta gv) (meta bvec))) body)))
      :else (refuse! :unmodelled-form form "an expansion of clojure.core/loop the model does not cover"))))

(defn- tr-letfn
  "`(letfn [(f [x] …) …] body)` or `(letfn* [f (fn f …) …] body)`: the functions are one group;
   the body calls them through entries."
  [locals form head [specs & body]]
  (let [fns (if (= 'letfn* head)
              (map (fn [[n f]] (assoc (parse-fn f) :name n)) (partition 2 specs))
              (map (fn [[n & more]] (assoc (parse-fn (list* 'fn n more)) :name n)) specs))
        {:keys [builders]} (local-group locals (map #(assoc % :fuel (:fuel (meta (:name %)))) fns))]
    (tr (merge locals (update-vals builders (fn [b] {::fn b}))) (single-body form body))))

(declare tr*)

(defn- inline-recursive-call
  "Translate a recursive HOF call whose SCC is `scc` (`hof/discover-scc`), binding every SCC
   member as one `local-group` whose value parameters enter `CljM.fix<k>` and whose fn
   parameters are captured invariants."
  [ops scc acc tail?]
  (let [{:keys [fns vars inlining root-idx root-vals]} (hof/scc-group-plan ops scc acc rest-term)]
    (binding [*ctx* (-> *ctx* (assoc :foreign-name nil) (update :inlining (fnil into #{}) inlining))]
      (let [{:keys [members enter]} (local-group {} fns vars)]
        (in-tail tail? #(enter (nth members root-idx) root-vals))))))

(defn- finish-inline-call
  "Dispatch an evaluated `inline-call` (`acc` of `{:a atom}` / `{:f builder}`) onto `v`'s
   chosen arity, specializing recursive HOF SCCs via `inline-recursive-call`."
  [{:keys [v sns arities form tail?]} acc]
  (if-let [ar-idx (hof/pick-arity-index arities (count acc))]
    (let [ar (nth arities ar-idx)
          n (count (:params ar))
          _ (when (some :f (drop n acc)) (refuse! :escaping-fn form))
          _ (when (contains? (:inlining *ctx*) [v ar-idx])
              (refuse! :recursion form "a recursive fn given a function argument"))
          fn-map (into {} (keep-indexed (fn [i d] (when (:f d) [i (:f d)])) acc))
          ops (hof-ops)]
      (if-let [scc (and (seq fn-map) (hof/discover-scc ops [v ar-idx fn-map] form))]
        (inline-recursive-call ops scc acc tail?)
        (let [ls (cond-> (zipmap (:params ar) (map #(if (:f %) {::fn (:f %)} (:a %)) acc))
                   (:rest ar) (assoc (:rest ar) (rest-term (map :a (drop n acc)))))]
          (binding [*ctx* (-> *ctx* (assoc :ns (the-ns sns) :foreign-name nil)
                              (update :inlining (fnil conj #{}) [v ar-idx]))]
            (in-tail tail? #(tr ls (:body ar)))))))
    (throws-term)))

(defn- inline-call
  "`(g arg …)` where some argument is a function: inline `g`'s source (`callees/inline-source`,
   read in its own namespace), its parameters bound to the argument values and functions; a
   function argument is translated in the caller's namespace where it is called. A recursive
   `g` whose fn arguments stay invariant across recursion is specialized as one recursive group
   (`inline-recursive-call`). nil when `g` has no source."
  [locals v args form tail?]
  (when-let [{src :form sns :ns} ((requiring-resolve 'writ.lean.clj-model.callees/inline-source) v)]
    (let [{:keys [arities]} (parse-fn src)
          caller {:ns (:ns *ctx*) :foreign-name (:foreign-name *ctx*) :group-vars (:group-vars *ctx*)}
          realized (fn [t] (clojure.walk/postwalk identity t))
          in-caller (fn [b] (fn [atoms] (binding [*ctx* (merge *ctx* caller)] (realized (b atoms)))))
          spec {:v v :sns sns :arities arities :form form :tail? tail?}]
      (letfn [(go [forms acc]
                (if (empty? forms)
                  (realized (finish-inline-call spec acc))
                  (if (fn-form? locals (first forms))
                    (with-fn locals (first forms) (fn [b] (go (rest forms) (conj acc {:f (in-caller b)}))))
                    (with-atom locals (first forms) (fn [a] (go (rest forms) (conj acc {:a a})))))))]
        (go args [])))))

(defn tr
  "Translate a Clojure form to a surface term of type `Option CljM.V` (`CljM.R` in throw
   mode). In throw mode, the context's :tail flag says the form's value is realised in full
   (`in-tail`); it is cleared here, so only the tails `tr*` passes it to see it."
  [locals form]
  (if (:tail *ctx*)
    (binding [*ctx* (assoc *ctx* :tail false)] (tr* locals form (throw-mode?)))
    (tr* locals form false)))

(defn- tr-symbol
  "A symbol not a local in value position: a def of constant data is its value
   (callees/constant-of), a shared one the constant it is defined as; anything else is
   refused, by why."
  [form]
  (if (class-qualified? form)
    (refuse! :interop form)
    (let [v (try (ns-resolve (:ns *ctx*) form) (catch Exception _ nil))]
      (cond (and (var? v) (.isDynamic ^clojure.lang.Var v)) (refuse! :dynamic-var form)
            (= form (:foreign-name *ctx*)) (refuse! :recursion form)
            (class? v) (refuse! :interop form)
            ;; a function as a value: returned, stored, or compared
            (and (var? v) (fn? @v)) (refuse! :escaping-fn form)
            ;; a def of constant data: its value
            (and (var? v) (not (.isDynamic ^clojure.lang.Var v)))
            ;; a shared one (the model checker's reachable set) is the constant its value
            ;; is defined as once (writ.lean.clj-model.literal), not a literal per use
            (if-let [c ((requiring-resolve 'writ.lean.clj-model.callees/constant-of) v)]
              (some-of (if (:shared c) (symbol (lit/shared! (:value c))) (literal (:value c))))
              (refuse! :unmodelled-form form))
            :else (refuse! :unmodelled-form form)))))

(defn- tr-map-literal [locals form]
  (check-literal-keys! form)
  (let [es (seq form)]
    (cond
      (every? constant? (keys form))
      (with-atoms locals (map val es)
        (fn [as] (some-of (vctor 'vmap (reduce (fn [acc [k a]] (vctor 'ventry (literal k) a acc))
                                               (vctor 'vnil) (reverse (map vector (map key es) as)))))))
      (= 1 (count form))
      (let [[k v] (first es)]
        (with-atoms locals [k v]
          (fn [[ka va]] (some-of (vctor 'vmap (vctor 'ventry ka va (vctor 'vnil)))))))
      :else
      (with-atoms locals (mapcat identity es)
        (fn [as]
          (let [chain (reduce (fn [acc [k a]] (vctor 'ventry k a acc))
                              (vctor 'vnil) (reverse (partition 2 as)))]
            (op-app "CljM.mapLit" [chain])))))))

(defn- tr-keyword-call
  "`(:k m)` or `(:k m d)`."
  [locals head args]
  (case (count args)
    1 (with-atoms locals args (fn [[m]] (op-app "CljM.get" [m (literal head)])))
    2 (with-atoms locals args (fn [[m d]] (op-app "CljM.get3" [m (literal head) d])))
    (with-atoms locals args (fn [_] (throws-term)))))   ;; a keyword takes 1 or 2 arguments

(defn- spec-call
  "A call of `head` with spec `spec` on the forms `args`: each a value, or a function where
   the spec takes one."
  [locals head spec args tail?]
  (let [n (count args)
        fn-pos (cond-> (set (keys (get-in spec [:hof n :fns])))
                 (:update spec) (conj 2)
                 (:update-in spec) (conj 2))]
    (letfn [(go [i forms acc]
              (cond
                (empty? forms) (op-call head spec acc tail?)
                (contains? fn-pos i)
                (with-fn locals (first forms) (fn [b] (go (inc i) (rest forms) (conj acc {:f b}))))
                :else
                (with-atom locals (first forms) (fn [a] (go (inc i) (rest forms) (conj acc {:a a}))))))]
      (go 0 args []))))

(defn- tr-core-call
  "A call of a core function (or a function outside clojure.core: resolve-call) `head`."
  [locals head args form tail?]
  (let [spec (resolve-call locals head form)]
    (cond
      (and (:into spec) (= 3 (count args)))
      (tr locals (comprehension/rewrite-into form #(core-name locals %) refuse!))
      (and (= "CljM.containsQ" (get-in spec [:fixed 2])) (= 2 (count args)) (seq? (first args)) (= 2 (count (first args))) (= 'set (core-name locals (ffirst args))))
      (with-atoms locals [(second (first args)) (second args)] #(op-app "CljM.memSet" %))  ;; (contains? (set xs) k): CljM.memSet
      ;; (= x x) of one local: one object, which = finds equal to itself (CljM.eqSelf)
      (and (= "CljM.eq" (:chain spec)) (= 2 (count args)) (symbol? (first args))
           (= (first args) (second args)) (contains? locals (first args)))
      (with-atom locals (first args) (fn [a] (cond-> (op-app "CljM.eqSelf" [a]) (:negate spec) negated)))
      :else
      (let [img (when (= "CljM.zipmap" (get-in spec [:fixed 2])) (comprehension/zipmap-image args #(core-name locals %)))]
        (spec-call locals head (if img comprehension/zip-image-spec spec) (or img args) tail?)))))

(defn- callee-uses-assumed-host?
  "Does var `v`'s source (or a callee it reaches) call a host member in `:assumed-hosts`?
   Such a non-recursive callee is inlined so its host calls see the law's quantified fn parameter."
  [v]
  (when-let [hosts (seq (:assumed-hosts *ctx*))]
    (let [inline-src (requiring-resolve 'writ.lean.clj-model.callees/inline-source)]
      (when-let [{src :form sns :ns} (inline-src v)]
        (boolean (seq (referenced-host-keys sns src (set (keys hosts)) inline-src)))))))

(defn- tr-call
  "A call whose head is a symbol no special form claims: a macro is expanded, a call of a
   HOF recursive group var dispatched, a call of a non-core function with a function argument
   (or reaching an assumed host member) inlined, any other call translated."
  [locals head args form tail?]
  (let [v (try (ns-resolve (:ns *ctx*) head) (catch Exception _ nil))]
    (if (and (var? v) (:macro (meta v)))
      (let [m (binding [*ns* (:ns *ctx*)] (macroexpand-1 form))]
        (if (identical? m form) (refuse! :unmodelled-form form) (in-tail tail? #(tr locals m))))
      (or (when-let [gv (and (var? v) (get (:group-vars *ctx*) v))]
            (when (and (map? gv) (::hof-call gv))
              ((::hof-call gv) locals args form)))
          (and (var? v) (not (str/starts-with? (str (:ns (meta v))) "clojure."))
               (not (fn? (get (:group-vars *ctx*) v)))
               (or (some #(fn-form? locals %) args) (callee-uses-assumed-host? v))
               (inline-call locals v args form tail?))
          (tr-core-call locals head args form tail?)))))

(def ^:private refused-heads
  "Special forms and core macros the model refuses, with why."
  '{try :try-catch, new :interop, . :interop, reify* :interop, deftype* :interop, import* :interop,
    clojure.core/import* :interop, set! :mutable-state, var :dynamic-var, def :side-effect,
    monitor-enter :side-effect, monitor-exit :side-effect, case* :dispatch,
    ;; a fn literal in value position (calls and function arguments are handled before)
    fn* :escaping-fn, fn :escaping-fn})

(defn- form-head
  "The name of `f`'s head, for writ.lean.clj-model.truthy: a special form, an intercepted let,
   or a clojure.core var's name; nil when `f` is no call or its head a local."
  [locals f]
  (when (and (seq? f) (symbol? (first f)) (not (contains? locals (first f))))
    (let [h (first f)
          c (core-macro-name h)]
      (cond (special-symbol? h) h
            (not= c h) c
            :else (core-name locals h)))))

(def ^:private truthy-view
  {:head form-head
   :expand (fn [f] (let [m (binding [*ns* (:ns *ctx*)] (macroexpand-1 f))] (when-not (identical? m f) m)))})

(defn- tr-if [locals form args tail?]
  (let [[c t e] args]
    (when-not (<= 2 (count args) 3) (refuse! :unmodelled-form form))
    (if-let [f (or (truthy/seq-test truthy-view locals c t e)
                   (when-let [c' (truthy/truthy-test truthy-view locals c)] (list 'if c' t e)))]
      (in-tail tail? #(tr locals f))
      (with-atom locals c
        (fn [ca] (list 'if (list 'CljM.truthy ca) (in-tail tail? #(tr locals t)) (in-tail tail? #(tr locals e))))))))

(defn- tr-special
  "A form whose head is a symbol: a special form or an intercepted core macro, else a call."
  [locals head args form tail?]
  (let [h (core-macro-name head)]
    (if-let [why (get refused-heads h)]
      (refuse! why form)
      (case h
        if (tr-if locals form args tail?)
        (let* let) (tr-let locals form (first args) (rest args) tail?)
        do (if-let [b (single-body form args)] (in-tail tail? #(tr locals b)) (some-of (vctor 'vnil)))
        quote (some-of (literal (first args)))
        throw (if (throw-mode?) (tr-throw locals (first args)) (no-claim))
        loop (tr locals (expand-loop form))
        loop* (tr-loop locals form (first args) (rest args))
        recur (if-let [r (get locals ::recur)]
                (if (::hof-call r)
                  ((::hof-call r) locals args form)
                  (with-atoms locals args (::fn r)))
                (refuse! :recursion form "recur outside a loop or a fn"))
        (letfn* letfn) (tr-letfn locals form h args)
        case (tr-case locals form args)
        for (in-tail tail? #(tr locals (comprehension/rewrite-for form refuse!)))
        ;; not and boolean answer their argument's truthiness only
        (if-let [f (and ('#{not boolean} (core-name locals head)) (= 1 (count args))
                        (truthy/truthy-test truthy-view locals form))]
          (tr locals f)
          (tr-call locals head args form tail?))))))

(def record-head
  "The head of `(record* tag [k …] m)`, a form no source spells: a defrecord's map->R on m, its
   class `tag` (a string, `clj-model/record-tag`'s) and its fields the keywords k
   (`CljM.mapToRec`). writ.lean.clj-model.laws builds a defrecord's constructors from it."
  'writ.lean.clj-model.translate/record*)

(def open-head
  "The head of `(open* m r [k …])`, a form no source spells: the open record of map m's
   entries and the other entries of r, those whose key is none of the record's keys k
   (`CljM.openRec`), as writ.lean.clj-model.laws builds a record a law ranges over."
  'writ.lean.clj-model.translate/open*)

(def plain-head
  "The head of `(plain-rest* r [k …])`, a form no source spells: true when the other entries
   of r an open record of keys k takes (`open-head`) hold no seq of unknown order and no
   infinite seq (`CljM.plainRest`), the premise writ.lean.clj-model.laws gives a law whose
   proof compares a record's other entries with themselves."
  'writ.lean.clj-model.translate/plain-rest*)

(def pr-str-head
  "The head of `(pr-str* v)`, a form no source spells: Jolt's `pr-str` on values whose printed
   form the model states exactly (`CljM.prStr`), none elsewhere; used by `writ.spec.values/drive`
   for its malformed-step error message while keeping `clojure.core/pr-str` refused in user code."
  'writ.lean.clj-model.translate/pr-str*)

(defn- tr-open
  "`(open* m r [k …])` (`open-head`) or `(plain-rest* r [k …])` (`plain-head`)."
  [locals [head & args :as form]]
  (let [ks (last args)
        open? (= open-head head)]
    ;; a record's keys are keywords, strings or integers (laws/record-desc), each its literal
    (when-not (and (= (if open? 3 2) (count args)) (vector? ks) (every? #(or (keyword? %) (string? %) (int? %)) ks))
      (refuse! :unmodelled-form form))
    (if open?
      (with-atoms locals (take 2 args) (fn [[m r]] (op-app "CljM.openRec" [m (chain-of (map literal ks)) r])))
      (with-atom locals (first args) (fn [r] (op-app "CljM.plainRest" [(chain-of (map literal ks)) r]))))))

(defn- tr-seq
  "A non-empty list form."
  [locals form tail?]
  (let [[head & args] form]
    (cond
      (keyword? head) (tr-keyword-call locals head args)
      (= record-head head)
      (let [[tag ks m] args]
        (when-not (and (= 3 (count args)) (string? tag) (vector? ks) (every? keyword? ks))
          (refuse! :unmodelled-form form))
        (with-atom locals m (fn [a] (op-app "CljM.mapToRec" [tag (chain-of (map literal ks)) a]))))
      (#{open-head plain-head} head) (tr-open locals form)
      (= pr-str-head head)
      (do (when-not (= 1 (count args)) (refuse! :unmodelled-form form))
          (with-atom locals (first args) (fn [a] (op-app "CljM.prStr" [a]))))
      ;; a function or a value in function position (head first, as Clojure evaluates it)
      (or (not (symbol? head)) (contains? locals head))
      (let [lv (when (symbol? head) (get locals head))]
        (if (and (map? lv) (::hof-call lv))
          ((::hof-call lv) locals args form)
          (with-fn locals head (fn [f] (with-atoms locals args (fn [as] (f as)))))))
      (::no-claim (meta form)) (no-claim)
      (and (throw-mode?) (throws-q? head))
      (if (= 1 (count args))
        (list 'CljM.R.throwsQ (in-tail true #(tr locals (first args))))
        (refuse! :unmodelled-form form))
      :else (tr-special locals head args form tail?))))

(defn- tr*
  "`tr`, `tail?` whether the form is realised in full where its value goes."
  [locals form tail?]
  (cond
    (symbol? form) (if (contains? locals form) (some-of (local-term locals form form)) (tr-symbol form))
    (or (constant? form) (char? form)) (some-of (literal form))
    (instance? java.util.regex.Pattern form) (refuse! :regex form)
    (vector? form) (with-atoms locals form (fn [as] (some-of (vctor 'vvec (chain-of as)))))
    (map? form) (tr-map-literal locals form)
    (set? form) (if (every? constant? form) (some-of (literal form)) (with-atoms locals (vec form) #(op-app "CljM.setLit" [(chain-of %)])))
    (and (seq? form) (seq form)) (tr-seq locals form tail?)
    (seq? form) (some-of (vctor 'vlist (vctor 'vnil)))    ;; ()
    :else (refuse! :unmodelled-form form)))

(defn defn->fn
  "`(defn name doc? attrs? [params] body…)` or `(defn name doc? attrs? ([params] body…) …)` (also
   defn-) → `(fn name …)`, the form the model translates."
  [form]
  (when-not (and (seq? form) (#{'defn 'defn- 'clojure.core/defn 'clojure.core/defn-} (first form)) (symbol? (second form)))
    (refuse! :unmodelled-form form "a defn"))
  (let [[_ fname & decl] form
        decl (if (string? (first decl)) (rest decl) decl)
        decl (if (map? (first decl)) (rest decl) decl)
        decl (if (and (seq? (first decl)) (map? (last decl))) (butlast decl) decl)]
    (list* 'fn fname decl)))

(defn fn-sort
  "The model's function sort of `k` arguments, `CljM.V → … → Option CljM.V`, as a type form."
  [k]
  (reduce (fn [acc _] (list '=> 'CljM.V acc)) '(Option CljM.V) (range k)))

(defn- param-fn
  "The builder of a function parameter `b` of the function sort taking `k` arguments: applied
   to them; called with another number it makes no claim (writ's generated fns answer any
   number of arguments)."
  [b k]
  (fn [atoms] (if (= k (count atoms)) (lift-term (list* b atoms)) (no-claim))))

(defn translate
  "Translate `(fn name? [x … & rest?] body)` read in namespace `ns`, at the arity taking `arity`
   arguments (by default its only one). Returns {:params [binder …] :fixed n :rest? bool :body
   term}: the body a term of type `Option CljM.V` over binders of type `CljM.V` (a variadic
   parameter is one binder, the extra arguments as a seq or nil). A recursive fn is entered as
   a group (`local-group`). `fn-name` (the foreign name) counts as a call of the function being
   defined. `opts`: :arity, :call-var (see the namespace doc), :mode :throw (the body a term
   of type `CljM.R`, see Throw mode), :fn-params {index arity} (those parameters of the
   function sort `fn-sort`, a law's fn binders; a recursive fn is refused them)."
  [fn-form ns fn-name & [{:keys [arity call-var mode fn-params assumed-hosts]}]]
  (let [{:keys [self arities] :as parsed} (parse-fn fn-form)
        ar (cond arity (hof/pick-arity arities arity)
                 (= 1 (count arities)) (first arities)
                 :else (refuse! :multi-arity fn-form))
        _ (when-not ar
            (throw (ex-info "clj-model: the fn literal's arity differs from the declared parameters"
                            {:kind :clj-model/arity :arity arity :form fn-form})))]
    (binding [*ctx* {:ns (the-ns ns) :foreign-name fn-name :counter (atom 0) :call-var call-var
                     :mode (or mode :option)}]
      (when (and (seq fn-params) (some #(or (neg? %) (>= % (count (:params ar)))) (keys fn-params)))
        (refuse! :escaping-fn fn-form))
      (let [all (all-params ar)
            binders (mapv fresh all)
            fn-map (into {} (for [[i k] fn-params] [i (param-fn (nth binders i) k)]))
            host-map (into {} (for [[k {:keys [index arity]}] assumed-hosts]
                                [k {:binder (nth binders index) :arity arity}]))]
        (binding [*ctx* (cond-> *ctx* (seq host-map) (assoc :assumed-hosts host-map))]
          {:params binders :fixed (count (:params ar)) :rest? (some? (:rest ar))
           :fn-params fn-params
           :body (if (recursive? parsed)
                   (let [ar-idx (.indexOf ^java.util.List arities ar)
                         ars (if (seq fn-map) (assoc arities ar-idx (assoc ar :fn-params fn-map)) arities)
                         val-bs (vec (keep-indexed (fn [i b] (when-not (contains? fn-map i) b)) binders))
                         {:keys [enter members]} (local-group {} [{:name (or self (gensym "fn")) :arities ars
                                                                   :fuel (:fuel (meta self))}])]
                     (enter (nth members ar-idx) val-bs))
                   (tr (into {} (map-indexed (fn [i [p b]]
                                               [p (if-let [f (get fn-map i)] {::fn f} b)]))
                             (map vector all binders))
                       (:body ar)))})))))

(defn with-translation
  "Run `(f)` in a translation context reading in namespace `ns` (to build a group's definitions
   outside `translate`, as writ.lean.clj-model.callees does), in `mode` (:option by default,
   or :throw). `f` must return realized terms."
  [ns f & [mode]]
  (binding [*ctx* {:ns (the-ns ns) :counter (atom 0) :mode (or mode :option)}] (f)))

(defn accepts?
  "Does a model of shape {:clj-model/fixed n :clj-model/rest? r} take `k` arguments?"
  [{:clj-model/keys [fixed rest?]} k]
  (if rest? (<= fixed k) (= fixed k)))

(defn pack-args
  "The model's argument terms for a call with argument terms `xs`: the fixed ones, then (for a
   variadic model) the extra ones as a seq, or nil."
  [{:clj-model/keys [fixed rest?]} xs]
  (if rest? (conj (vec (take fixed xs)) (rest-term (drop fixed xs))) (vec xs)))

(defn model-defn
  "The `a/defn ^:lean` form defining the model of `fn-form` as `kname`; its metadata carries
   :clj-model/fixed and :clj-model/rest? (the shape of its parameters). `opts` as `translate`;
   in throw mode the model is `CljM.R.toOpt` of the throw-mode body (ret v → some v, thr and nc
   → none), so it keeps the type `Option CljM.V`."
  [kname fn-form ns fn-name & [opts]]
  (let [{:keys [params body fixed rest? fn-params]} (translate fn-form ns fn-name opts)]
    (with-meta
      (list 'writ.lean.core/defn (symbol kname)
            (vec (mapcat (fn [i p] [p :- (if-let [k (get fn-params i)] (fn-sort k) 'CljM.V)]) (range) params))
            '(Option CljM.V) (if (= :throw (:mode opts)) (list 'CljM.R.toOpt body) body))
      {:clj-model/fixed fixed :clj-model/rest? rest?})))
