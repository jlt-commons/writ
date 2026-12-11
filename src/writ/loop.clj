(ns writ.loop
  "Certified entry, preservation, termination, and exit checks for one loop."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.lower :as l]
            [writ.measure :as measure]
            [writ.solve :as solve]
            [writ.termination :as termination]))

(defn- fail! [stage msg model]
  (throw (ex-info (str "Writ: " stage msg
                       (when (seq model) (str "; counterexample " (pr-str model))))
                  {:writ/error true :loop/stage stage})))

(def ^:dynamic *target*
  "The namespace the loop's source lives in. Lowering expands macros as
  that namespace sees them, so a `recur` a required macro writes is seen
  and counted; with no such namespace loaded, nothing is certified."
  nil)

(defn- lower [form locals]
  (let [n (some-> *target* find-ns)]
    (when (and *target* (nil? n))
      (fail! "loop source" (str ": namespace " *target* " is not loaded, so its macros cannot be expanded") {}))
    (binding [l/*locals* locals *ns* (or n *ns*)] (l/lower form))))

(defn- positional [form params]
  (let [[_ bs body] form
        temps (mapv #(gensym (str "loop-param%" % "-")) (range (count bs)))
        body (reduce (fn [b [p t]] (l/subst-var b p t)) body (map vector bs temps))]
    (reduce (fn [b [t p]] (l/subst-var b t p)) body (map vector temps params))))

(defn- loop-expression [form bindings actual-bindings]
  (let [temps (mapv #(gensym (str "loop-binding%" % "-")) (range (count bindings)))
        form (reduce (fn [f [b t]] (l/subst-var f b t)) form (map vector bindings temps))]
    (reduce (fn [f [t b]] (l/subst-var f t b)) form (map vector temps actual-bindings))))

(def ^:dynamic *literal-type*
  "The type a loop binding started at a nonnegative integer literal gets:
  Nat under a loop-spec, whose invariant may rely on it; Int for a loop
  checked with no spec, where nothing says it stays nonnegative."
  'Nat)

(defn- core-op
  "The clojure.core arithmetic fn an invoke calls, or nil: a head a local
  shadows is the local's, not core's."
  [ast locals]
  (when (and (= :invoke (:op ast)) (= :ref (get-in ast [:fn :op])))
    (let [s (get-in ast [:fn :name])]
      (when (and (symbol? s)
                 (or (nil? (namespace s)) (= "clojure.core" (namespace s)))
                 (not (contains? locals (symbol (name s)))))
        (symbol (name s))))))

(defn- arithmetic-type
  "The type core arithmetic h gives integer args of types ts, or nil when
  h is not integer-closed at that arity."
  [h ts]
  (let [n (count ts)
        nat? (every? #{'Nat} ts)]
    (case h
      inc (when (= 1 n) (if nat? 'Nat 'Int))
      dec (when (= 1 n) 'Int)
      (+ *) (if nat? 'Nat 'Int)
      - 'Int
      (quot rem mod) (when (= 2 n) (if nat? 'Nat 'Int))
      nil)))

(declare infer-type)

(defn- invoke-type [ast outer locals]
  (let [h (core-op ast locals)
        ts (map #(infer-type % outer locals) (:args ast))]
    (when (and h (pos? (count ts)) (every? #{'Nat 'Int} ts))
      (arithmetic-type h ts))))

(defn- infer-type
  "Nat, Int or nil for a loop binding's initial value: only integer
  literals, integer-typed names and integer-closed core arithmetic count,
  so a ratio or a double -- (/ n 2), (double n), a user fn -- is never
  given an integer measure."
  [ast outer locals]
  (cond
    (= :lit (:op ast)) (let [v (:val ast)] (when (integer? v) (if (neg? v) 'Int *literal-type*)))
    (= :ref (:op ast)) (get outer (:name ast))
    (= :invoke (:op ast)) (invoke-type ast outer locals)
    :else nil))

(defn- context [params bindings inits sig]
  (let [outer (zipmap params (:params sig))
        locals (into (set params) bindings)
        types (merge outer (into {} (map (fn [[b init]] [b (infer-type init outer locals)]) (map vector bindings inits))))]
    (assoc (measure/context locals)
           :bound locals
           :values locals
           :value-types types
           :return-type (:ret sig)
           :typed? true)))

(defn- and-form [xs]
  (if (seq xs) (into [:and] xs) true))

(defn- optional [x]
  (if x [x] []))

(defn- nat-facts [types]
  (vec (for [[v t] types :when (= 'Nat t)] [:>= v 0])))

(defn- formula [env form]
  (:form (measure/formula form env)))

(defn- term [env form]
  (:form (measure/term form env)))

(defn- guard-formula
  "A path test's formula, or true when the solver cannot read it -- it is
  outside the linear fragment, or reads a binding that is not an integer,
  such as (= state :idle): leaving it out only weakens what the
  obligation assumes."
  [env test]
  (try (formula env test)
       (catch clojure.lang.ExceptionInfo e
         (if (:writ/error (ex-data e)) true (throw e)))))

(def ^:dynamic *collect-obligations*
  "Build obligation formulas without invoking the solver."
  false)

(def ^:dynamic *stages*
  "The obligations to build, a set of their keys; nil for all of them."
  nil)

(defn- stage? [k]
  (or (nil? *stages*) (contains? *stages* k)))

(defn- guidance [stage]
  (case stage
    "loop invariant fails on entry"
    "Check the initial loop bindings and the invariant clauses that must hold on entry."

    "loop invariant is not preserved"
    "Under the current invariant and loop guard, the `recur` arguments must re-establish the invariant; fix those arguments or the invariant."

    "recur does not decrease the loop measure"
    "Make the first changed measure component nonnegative and strictly smaller, with earlier components unchanged, on this guard path."

    "recur does not keep a Nat binding nonnegative"
    "Change the `recur` argument, or add a guard or invariant clause that proves the new Nat value nonnegative."

    "loop exit does not satisfy :ensures"
    "Inspect the negated loop guard, invariant, return expression, and :ensures; the counterexample does not identify one unique culprit."

    "Simplify the obligation to the documented linear integer fragment."))

(defn- prove [& [stage formula decls model where]]
  (if *collect-obligations*
    {:stage stage :formula formula :decls decls :model model}
    (let [r (measure/valid? formula decls)]
      (case (:result r)
        :valid {:formula formula :decls decls :certificate (:certificate r)}
        :invalid (fail! stage (str where (when where ",") " is not satisfied; obligation " (pr-str formula)
                                   ". " (guidance stage))
                        (:model r))
        (fail! stage (str where (when where ",") " could not be proved: " (:reason r)
                          ". " (guidance stage))
               {})))))

(defn- lex-cases [old new]
  (mapv (fn [k]
          (and-form
            (concat (map (fn [j] [:= (nth old j) (nth new j)]) (range k))
                    [[:>= (nth new k) 0] [:< (nth new k) (nth old k)]])))
        (range (count old))))

;; A loop's body is a tree of `if`, `case`, `let` and `do` (and the macros
;; that expand to them: `cond`, `when`, `if-let`, ...) whose leaves are
;; either a `recur` to the loop or an exit expression. Each leaf carries
;; its path: the tests on the way to it, each as it reads there.

(defn- ast-not [test]
  {:op :invoke :fn {:op :ref :name 'not} :args [test]})

(defn- ast-eq [scrut c]
  {:op :invoke :fn {:op :ref :name '=} :args [scrut {:op :lit :val c}]})

(defn- case-test
  "The test a `case` clause matches on: a list of constants matches any."
  [scrut c]
  (if (seq? c)
    {:op :invoke :fn {:op :ref :name 'or} :args (mapv #(ast-eq scrut %) c)}
    (ast-eq scrut c)))

(defn- inline
  "ast with each let-bound name of binds replaced by what it is bound to.
  The names are unique (the lets are uniquified), so nothing is captured."
  [ast binds]
  (if (empty? binds)
    ast
    (walk/postwalk #(if (and (map? %) (= :ref (:op %)) (contains? binds (:name %)))
                      (get binds (:name %))
                      %)
                   ast)))

(defn- leaves
  "The recur and exit leaves of a loop body, in order, each with its path."
  [ast path binds]
  (case (:op ast)
    :if (let [t (inline (:test ast) binds)]
          (concat (leaves (:then ast) (conj path t) binds)
                  (leaves (:else ast) (conj path (ast-not t)) binds)))
    :case (let [s (inline (:scrut ast) binds)
                tests (mapv #(case-test s (:test %)) (:clauses ast))]
            ;; a case no clause matches throws, so with no default that
            ;; path leaves the loop without a value
            (concat (mapcat (fn [c t] (leaves (:body c) (conj path t) binds)) (:clauses ast) tests)
                    (when (:default ast)
                      (leaves (:default ast) (into path (map ast-not tests)) binds))))
    :let (let [u (l/uniquify ast)
               binds (reduce (fn [b [x init]] (assoc b x (inline init b))) binds (:bindings u))]
           (leaves (:body u) path binds))
    :do (leaves (:ret ast) path binds)
    :recur [{:path path :recur ast :args (mapv #(inline % binds) (:args ast))}]
    [{:path path :exit (inline ast binds)}]))

(defn- frame-recurs
  "The recur nodes in ast that rebind the loop it sits in -- after
  macroexpansion, so a recur a macro writes counts -- skipping the loops
  and fns nested in it, whose recurs are theirs."
  [ast]
  (cond
    (map? ast) (case (:op ast)
                 :recur (cons ast (mapcat frame-recurs (:args ast)))
                 (:loop :fn) nil
                 (mapcat frame-recurs (vals ast)))
    (sequential? ast) (mapcat frame-recurs ast)
    :else nil))

(defn- loop-body
  "The loop's recur sites and exits, read off its expanded body: every
  recur to this loop must be a leaf of the body's `if`/`case`/`let`/`do`
  tree, and there must be at least one of each. The source-level shape
  check alone can be fooled by a macro, so this is what the obligations
  rest on."
  [body-ast]
  (let [rs (frame-recurs body-ast)
        ls (leaves body-ast [] {})
        sites (vec (filter :recur ls))
        exits (vec (filter #(contains? % :exit) ls))]
    (when-not (and (seq sites) (seq exits) (= (count rs) (count sites)))
      (fail! "loop shape" (str ": after macroexpansion every `recur` to the loop must be in tail position,"
                               " at the end of a path through `if`, `cond`, `case`, `let` or `do`, with"
                               " at least one path that exits the loop; found "
                               (count rs) " recur(s), " (count sites) " in tail position, and "
                               (count exits) " exit(s)")
             {}))
    {:sites sites :exits exits}))

(defn- show [ast]
  (let [f (fn [a] (if (= :recur (:op a))
                    (apply list 'recur (map termination/form (:args a)))
                    (termination/form a)))]
    (str/replace (try (pr-str (f ast)) (catch Exception _ "...")) #"__\d+" "")))

(defn- where
  "Which of a loop's n leaves leaf i of kind is, and its path, or nil
  when it is the only one."
  [kind i n {:keys [path recur exit]}]
  (when (< 1 n)
    (str " at " kind " " (inc i) " of " n ", " (show (or recur exit))
         (when (seq path) (str " when " (str/join " and " (map show path)))))))

(defn- entry-obligation [env invariant-form req]
  (let [hyps (vec (concat (nat-facts (:value-types env)) (optional req)))]
    (prove "loop invariant fails on entry"
           [:=> (and-form hyps) (formula env invariant-form)]
           @(:decls env) {})))

;; The preservation, termination and Nat obligations all reason about one
;; trip round the loop through one recur site: `step` holds its
;; :invariant, the tests on its :path, the caller's :req formula, the
;; loop's :bindings, the :recur-args they are rebound to, and :where, the
;; site as a report names it.

(defn- step-hyps [env {:keys [invariant path req]}]
  (vec (concat (nat-facts (:value-types env)) (optional req)
               [(formula env invariant)] (map #(guard-formula env %) path))))

(defn- preservation-obligation [env {:keys [invariant bindings recur-args where] :as step}]
  (let [next-env (assoc env :subst (zipmap bindings recur-args))]
    (prove "loop invariant is not preserved"
           [:=> (and-form (step-hyps env step)) (formula next-env invariant)]
           @(:decls env) {} where)))

(defn- termination-obligation [env measures {:keys [bindings recur-args where] :as step}]
  (let [old (mapv #(term env %) measures)
        next-env (assoc env :subst (zipmap bindings recur-args))
        new (mapv #(term next-env %) measures)
        cases (lex-cases old new)
        goal (if (= 1 (count cases)) (first cases) (into [:or] cases))]
    (prove "recur does not decrease the loop measure"
           [:=> (and-form (step-hyps env step)) goal]
           @(:decls env) {} where)))

(defn- nat-preservation-obligation [env {:keys [bindings recur-args where] :as step}]
  (let [next-env (assoc env :subst (zipmap bindings recur-args))
        hyps (step-hyps env step)]
    (mapv (fn [[b _]]
            (prove "recur does not keep a Nat binding nonnegative"
                   [:=> (and-form hyps) [:>= (term next-env {:op :ref :name b}) 0]]
                   @(:decls next-env) {} where))
          (filter #(= 'Nat (second %)) (:value-types env)))))

(defn- exit-obligation [env ensures-form invariant-form path req exit-expr where]
  (when ensures-form
    (let [exit-env (assoc env :subst {'result exit-expr}
                          :values (conj (:values env) 'result)
                          :value-types (assoc (:value-types env) 'result (:return-type env)))
          hyps (step-hyps env {:invariant invariant-form :path path :req req})]
      (prove "loop exit does not satisfy :ensures"
             [:=> (and-form hyps) (formula exit-env ensures-form)]
             @(:decls exit-env) {} where))))

(defn- per-leaf
  "The obligations f builds at each leaf: one leaf's as it always was, so
  the evidence of a loop with one recur and one exit is unchanged, and
  several leaves' as a vector in leaf order."
  [f xs]
  (let [os (mapv f xs)]
    (if (= 1 (count os)) (first os) os)))

(defn- check-fn [spec anns contracts]
  (let [{:keys [bindings opts body]} spec
        sig (get anns (:fn spec))
        params (vec (get spec :params))
        raw-bindings (vec (take-nth 2 (second body)))
        loop-ast (lower body (into (set params) raw-bindings))
        actual-bindings (mapv first (:bindings loop-ast))
        env (context params actual-bindings (mapv second (:bindings loop-ast)) sig)
        requires (get-in contracts [(:fn spec) :requires])
        ensures (get-in contracts [(:fn spec) :ensures])
        requires-form (when requires (lower (positional requires params) (set params)))
        invariant-form (lower (positional (:invariant opts) actual-bindings) (into (set params) actual-bindings))
        {:keys [sites exits]} (loop-body (:body loop-ast))
        entry-env (assoc env :subst (zipmap actual-bindings (mapv second (:bindings loop-ast))))
        ensures-form (when ensures (lower (positional ensures (conj params 'result)) (into (set params) actual-bindings)))
        ;; each stage reads the :requires formula afresh, as it always has
        req #(when requires-form (formula env requires-form))
        steps (fn [] (map-indexed (fn [i site]
                                    {:invariant invariant-form :path (:path site) :req (req)
                                     :bindings actual-bindings :recur-args (:args site)
                                     :where (where "recur" i (count sites) site)})
                                  sites))
        measures #(mapv (fn [d] (lower (loop-expression d bindings actual-bindings) (into (set params) actual-bindings)))
                        (:decreases opts))]
    {:entry (when (stage? :entry)
              (entry-obligation entry-env invariant-form (req)))
     :termination (when (and (stage? :termination) (not (:deferred-termination spec)))
                    (let [ms (measures)] (per-leaf #(termination-obligation env ms %) (steps))))
     :preservation (when (stage? :preservation)
                     (per-leaf #(preservation-obligation env %) (steps)))
     :nat-preservation (when (stage? :nat-preservation)
                         (per-leaf #(nat-preservation-obligation env %) (steps)))
     :exit (when (and (stage? :exit) ensures-form)
             (per-leaf (fn [[i x]]
                         (exit-obligation env ensures-form invariant-form (:path x) (req) (:exit x)
                                          (where "exit" i (count exits) x)))
                       (map-indexed vector exits)))}))

(defn- closed-type
  "Binding b's type t, when every trip round the loop keeps b a t, so a
  law may quantify b over t; else nil. A Nat binding is kept nonnegative
  by its own obligation and an Int one must be rebound to integer
  arithmetic; any other is rebound to itself, or a list to its rest."
  [env b t arg]
  (cond
    (nil? t) nil
    (= {:op :ref :name b} (select-keys arg [:op :name])) t
    (contains? '#{Nat Int} t) (when (try (term env arg) true (catch clojure.lang.ExceptionInfo _ false)) t)
    (and (seq? t) (= 'List (first t))
         (= :invoke (:op arg)) (contains? '#{rest next} (core-op arg (:bound env)))
         (= 1 (count (:args arg)))
         (= {:op :ref :name b} (select-keys (first (:args arg)) [:op :name])))
    t
    :else nil))

(defn- loop-parts
  "The lowered loop of a spec completed with its fn's form: its params,
  sig, binding names, typing context, and its recur sites and exits."
  [spec anns]
  (let [{:keys [body]} spec
        sig (get anns (:fn spec))
        params (vec (get spec :params))
        raw-bindings (vec (take-nth 2 (second body)))
        loop-ast (lower body (into (set params) raw-bindings))
        actual (mapv first (:bindings loop-ast))]
    (merge {:sig sig :params params :actual actual
            :env (context params actual (mapv second (:bindings loop-ast)) sig)}
           (loop-body (:body loop-ast)))))

(defn- termination-laws*
  "The deferred termination laws of a loop-spec whose measure is proved
  as ordinary laws (writ.termination/loop-law), one per recur site."
  [spec anns contracts]
  (let [{:keys [bindings opts]} spec
        f (:fn spec)
        {:keys [sig params actual env sites]} (loop-parts spec anns)
        locals (into (set params) actual)
        requires (get-in contracts [f :requires])
        ;; a binding keeps its type only if every site keeps it
        types (into {} (keep (fn [[i b]]
                               (let [t (get (:value-types env) b)]
                                 (when (every? #(closed-type env b t (nth (:args %) i)) sites)
                                   [b t]))))
                    (map-indexed vector actual))
        render termination/form
        base {:fn f :params params :param-types (vec (:params sig))
              :bindings actual :binding-types types
              ;; the contract's own forms, in the loop's names, as a law
              ;; would state them; lowering checks they read
              :requires (when requires (doto (positional requires params) (lower (set params))))
              :invariant (doto (positional (:invariant opts) actual) (lower locals))
              :measures (mapv #(doto (loop-expression % bindings actual) (lower locals)) (:decreases opts))}]
    (vec (map-indexed (fn [i {:keys [path args]}]
                        ;; a path test on a binding the law cannot
                        ;; quantify, such as (= state :idle), is left
                        ;; out: it only weakens what the law assumes
                        (let [untyped (set (remove types actual))
                              reads? (fn [t] (some #(and (map? %) (= :ref (:op %)) (contains? untyped (:name %)))
                                                   (tree-seq (some-fn map? sequential?) #(if (map? %) (vals %) (seq %)) t)))
                              ts (mapv render (remove reads? path))]
                          (termination/loop-law
                            (assoc base
                                   :ordinal (inc i)
                                   :test (case (count ts) 0 nil 1 (first ts) (apply list 'and ts))
                                   :recur-args (mapv render args)))))
                      sites))))

(defn- defn-parts
  "A defn form's params and body, past its docstring and attribute map."
  [form]
  (let [tail (drop 2 form)
        tail (if (string? (first tail)) (rest tail) tail)
        tail (if (map? (first tail)) (rest tail) tail)]
    {:params (first tail) :body (rest tail)}))

(defn- recur-form? [x]
  (and (seq? x) (= 'recur (first x))))

(defn- layout-problem
  "Why the loop is not one tail `loop` with one body expression, or nil."
  [body loops lp]
  (cond
    (empty? loops) "names no loop in the implementation"
    (< 1 (count loops)) (str "supports exactly one loop, found " (count loops))
    (not (and (= 1 (count body)) (seq? lp) (= 'loop (first lp))))
    "needs the loop to be the fn's tail expression"
    (not= 3 (count lp))
    "needs one expression as the loop body, branching with `if`, `cond` or `case` to its `recur`s and exits"
    :else nil))

(defn- recur-problem
  "Why the loop body plainly cannot be a tree of branches ending in tail
  `recur`s and exits, or nil. Where each `recur` sits is decided on the
  expanded body (loop-body), which a macro cannot fool."
  [loop-body]
  (let [recurs (filter recur-form? (tree-seq coll? seq loop-body))]
    (cond
      (empty? recurs)
      "needs a continue branch with a tail `recur`, and a normal exit expression on another path"
      (recur-form? loop-body)
      "needs a tail `recur` and an exit, the loop body branching between them with `if`, `cond` or `case`; this body only recurs"
      (some (fn [r] (some #(some recur-form? (tree-seq coll? seq %)) (rest r))) recurs)
      "needs `recur` arguments free of `recur`"
      :else nil)))

(defn shape-problem
  "Why f's defn form is outside the loop shape writ certifies -- one tail
  `loop` whose body branches, through `if`, `cond`, `case`, `let` and
  `do`, to tail `recur`s and recur-free exits -- or nil when it fits as
  far as its source shows. n is the binding count a loop-spec gives, or
  nil."
  [form n]
  (let [{:keys [body]} (defn-parts form)
        loops (filter #(and (seq? %) (= 'loop (first %))) (tree-seq coll? seq body))
        lp (first body)
        [_ bvec loop-body] (when (seq? lp) lp)]
    (or (layout-problem body loops lp)
        (recur-problem loop-body)
        (when (and n (not= (* 2 n) (count bvec)))
          (str "has " n " positional binding(s), but the loop has " (quot (count bvec) 2)
               "; make the spec binding vector match the loop's binding order")))))

(defn- unshadow
  "The loop form with each binding that shadows one of params renamed,
  the same way every time: the obligations quantify the fn's params and
  the loop's bindings side by side, and a loop `n` read as the param `n`
  would let the fn's :requires speak of the loop's `n`."
  [loop-form params]
  (let [[head bvec & body] loop-form
        taken (set (filter symbol? (tree-seq coll? seq loop-form)))
        fresh (fn [b] (first (remove taken (iterate #(symbol (str % "-loop")) (symbol (str b "-loop"))))))
        rename (fn [form env] (reduce (fn [f [b r]] (l/subst-var f b r)) form env))
        [bvec env] (reduce (fn [[out env] [b init]]
                             (let [init (rename init env)]
                               (if (and (symbol? b) (contains? (set params) b))
                                 (let [r (fresh b)] [(conj out r init) (assoc env b r)])
                                 [(conj out b init) (if (symbol? b) (dissoc env b) env)])))
                           [[] {}]
                           (partition 2 bvec))]
    (apply list head bvec (map #(rename % env) body))))

(defn- with-form
  "spec with the fn's params and loop body, from its defn form."
  [spec form]
  (let [{:keys [params body]} (defn-parts form)]
    (assoc spec :params params :body (unshadow (first body) params))))

(defn- guard-candidates
  "Measures read off the loop's guard, in the spec's binding names."
  [{:keys [bindings params body]}]
  (let [raw (vec (take-nth 2 (second body)))
        loop-ast (lower body (into (set params) raw))
        actual (mapv first (:bindings loop-ast))]
    (for [ms (termination/guard-measures (:body loop-ast))]
      (mapv #(loop-expression % actual bindings) ms))))

(defn- defaults [spec]
  (update spec :opts #(merge {:invariant (list 'fn (:bindings spec) true)} %)))

(defn- inferred-measure
  "The first guard-read measure whose termination obligation certifies
  under spec's invariant, or nil."
  [spec anns contracts]
  (some (fn [d]
          (let [s (assoc-in spec [:opts :decreases] d)]
            (try (binding [*stages* #{:termination}] (check-fn s anns contracts))
                 s
                 (catch Exception _ nil))))
        (guard-candidates spec)))

(defn complete
  "The loop-spec with what it leaves out filled in: an invariant of `true`,
  and a :decreases read off the loop guard when none is given. The measure
  is inferred only when its certificate checks, so it is as certain as a
  written one; when none is found, a failure saying to write it."
  [spec anns contracts form]
  (let [spec (defaults spec)]
    (if (get-in spec [:opts :decreases])
      spec
      (let [found (inferred-measure (with-form spec form) anns contracts)]
        (when-not found
          (fail! (str "`loop-spec " (:fn spec) "`")
                 " gives no :decreases, and no measure read off the loop's guard decreases at its `recur`; give one"
                 {}))
        (assoc-in spec [:opts :decreases] (get-in found [:opts :decreases]))))))

(defn terminates?
  "Whether the tail loop of f's defn form provably terminates with no
  loop-spec: an invariant of `true`, a guard-read measure, and each Nat
  binding kept nonnegative, all with checked certificates."
  [form sig]
  (try
    (let [f (second form)
          {:keys [params]} (defn-parts form)
          bindings (vec (take-nth 2 (second (first (:body (defn-parts form))))))]
      (when (and (nil? (shape-problem form nil)) (every? symbol? params) (every? symbol? bindings))
        (binding [*literal-type* 'Int]
          (when-let [s (inferred-measure (with-form (defaults {:fn f :bindings bindings :opts {}}) form)
                                         {f sig} {})]
            (binding [*stages* #{:termination :nat-preservation}]
              (check-fn s {f sig} {}))
            true))))
    (catch Exception _ nil)))

(defn termination-laws
  "The laws a loop-spec's deferred measure decrease is proved by, one per
  recur site, f:loop-decreases:1 on; the spec's form is f's defn form."
  [spec anns contracts form]
  (termination-laws* (with-form spec form) anns contracts))

(defn deferred-law-names
  "The names of the laws a loop's deferred measure decrease is proved by,
  read off its source: one per recur site. loop is a bundle's loop
  evidence, {:target :form :spec}."
  [{:keys [target form spec]}]
  (binding [*target* target]
    (let [n (count (:sites (loop-parts (with-form spec form) {})))]
      (mapv #(symbol (str (:fn spec) ":loop-decreases:" %)) (range 1 (inc n))))))

(defn linear-measure?
  "Whether the loop-spec's measure is in the linear fragment the solver
  certifies, as its termination obligation reads it."
  [spec anns contracts form]
  (try (binding [*collect-obligations* true *stages* #{:termination}]
         (check-fn (with-form spec form) anns contracts))
       true
       (catch clojure.lang.ExceptionInfo e
         (if (:measure/unsupported (ex-data e)) false (throw e)))))

(defn- spec-obligations [specs anns contracts forms]
  (into {}
        (map (fn [spec]
               (let [f (first (filter #(and (seq? %) (= (:fn spec) (second %))) forms))]
                 [(:fn spec) (check-fn (with-form spec f) anns contracts)]))
             specs)))

(defn check-specs [specs anns contracts forms]
  (spec-obligations specs anns contracts forms))

(defn- law-parts [prop]
  (when-not (and (seq? prop) (= 'forall (first prop)))
    (fail! "loop evidence" " has a non-universal law proposition" {}))
  (loop [p prop, binders []]
    (if (and (seq? p) (= 'forall (first p)))
      (recur (nth p 2) (into binders (partition 2 (second p))))
      {:binders binders :body p})))

(defn- law-contracts [prop target f]
  (let [{:keys [binders body]} (law-parts prop)
        params (mapv first binders)
        implication? (and (seq? body) (= '=> (first body)))
        requires (when implication? (list 'fn params (nth body 1)))
        post (if implication? (nth body 2) body)
        call (apply list (symbol (str target) (str f)) params)
        ensures (list 'fn (conj (vec params) 'result)
                      (walk/postwalk #(if (= call %) 'result %) post))]
    {:param-types (mapv second binders)
     :contracts (cond-> {:ensures ensures}
                  requires (assoc :requires requires))}))

(defn- replay-obligation [expected provided]
  (cond
    (or (nil? expected) (nil? provided)) (= expected provided)
    (vector? expected) (and (vector? provided)
                            (= (count expected) (count provided))
                            (every? true? (map replay-obligation expected provided)))
    :else (and (= (:formula expected) (:formula provided))
               (= (:decls expected) (:decls provided))
               (solve/verify (:formula expected) (:decls expected) (:certificate provided)))))

(defn replay
  "Replay every loop certificate against obligations regenerated from the law
  proposition and implementation form, without running proof search."
  [{:keys [target form spec sig prop certificates]}]
  (try
    (when-not (find-ns target) (require target))
    (let [f (second form)
          {:keys [contracts param-types]} (law-contracts prop target f)
          expected (when (= param-types (vec (:params sig)))
                     (get (binding [*collect-obligations* true *target* target]
                            (spec-obligations [spec] {f sig} {f contracts} [form])) f))]
      (and (map? expected)
           (= (set (keys expected)) (set (keys certificates)))
           (every? true? (map #(replay-obligation (get expected %) (get certificates %))
                              (keys expected)))))
    (catch Throwable _ false)))

(defn deferred-laws
  "{name prop} of the laws a loop's deferred measure decrease is proved
  by, regenerated from its bundle evidence {:target :form :spec :sig} and
  prop, the law its certificates prove; nil when they cannot be."
  [{:keys [target form spec sig prop]}]
  (try
    (when-not (find-ns target) (require target))
    (let [f (second form)
          {:keys [contracts]} (law-contracts prop target f)]
      (binding [*target* target]
        (into {} (map (juxt :name :prop)) (termination-laws spec {f sig} {f contracts} form))))
    (catch Throwable _ nil)))
