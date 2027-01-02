(ns writ.prove.translate
  "Turn Clojure into prover terms.

  Definitions and law terms are lowered by writ.lower (so cond, when,
  if-let, and, or and destructuring are already let and if), then read
  into terms.  Only the fragment the rewrite rules model is accepted:
  anything else -- a core fn not in `core-fns`, host calls, named or variadic local fns, a
  computed value called as a fn -- raises `outside`, and a law that
  needs it is left to testing.  A
  loop becomes a recursive definition of its own, over its bindings and
  the locals it closes over, and recur a call of it."
  (:require [writ.lower :as l]
            [writ.prove.term :as t]))

(def core-fns
  "The clojure.core fns the prover models."
  '#{seq first rest next second empty? count cons list vector vec concat
     filter map not = not= < <= > >= + - * inc dec zero? pos? neg? nth identity apply
     reduce integer? max min abs every? some quot mod rem contains? boolean
     bit-shift-left bit-shift-right set hash-set into mapcat
     sort sort-by distinct reverse last butlast take drop str name keyword
     vector? sequential? map? get nil? some?
     keyword? symbol? string? char? boolean?
     hash-map array-map assoc dissoc merge keys vals get-in assoc-in update update-in
     subvec mapv filterv keep remove not-any? range conj number? fn?
     complement comp key val even? odd? map-indexed repeat true? false? merge-with zipmap
     set? disj})

(def ^:private vector-fns
  "The clojure.core fns whose value is always a vector."
  '#{vec mapv filterv subvec vector})

(defn- strip-meta
  "Symbol s without source metadata."
  [s]
  (if (and (symbol? s) (meta s)) (with-meta s nil) s))

(defn- vector-deps
  "If term t, as translated, is a vector (a vector literal, a call of a fn
  that makes one, conj or into onto one, or an if of two), returns the set
  of vector-local parameter symbols it relied on; otherwise nil."
  [t]
  (cond
    (::vector-deps (meta t)) (::vector-deps (meta t))
    (or (::vector (meta t)) (= :vector (t/sq-kind t))) #{}
    (= :if (t/head t)) (when-let [a (vector-deps (nth t 2))]
                         (when-let [b (vector-deps (nth t 3))]
                           (into a b)))
    :else nil))

(def value-fns
  "The clojure.core fns that may be passed as values: the modelled ones,
  and pure predicates the prover keeps opaque."
  (into core-fns '#{odd? even? nil? some? true? false?}))

(defn outside!
  "Signal a form the prover does not model."
  [what]
  (throw (ex-info (str "outside the prover: " what) {::outside what})))

(defn outside-reason [ex] (::outside (ex-data ex)))

(defn- scalar? [x]
  (or (nil? x) (number? x) (string? x) (keyword? x) (char? x) (boolean? x) (symbol? x)))

(defn- plain-data?
  "A scalar, or a sequential, map or set of plain data."
  [x]
  (or (scalar? x)
      (and (sequential? x) (every? plain-data? x))
      (and (map? x) (every? plain-data? (keys x)) (every? plain-data? (vals x)))
      (and (set? x) (every? plain-data? x))))

(defn- constant
  "The value of a def the name refers to, when it is plain data the prover
  can hold: a scalar, or a sequential, map or set of plain data.  Code is pure, so a
  def's value is fixed once its namespace is loaded; nil otherwise."
  [ctx s]
  (let [v (try (if-let [n (some-> (:ns ctx) find-ns)]
                 ;; in the code's namespace, so an alias (ewd/nodes) reads as there
                 (ns-resolve n s)
                 (when (namespace s) (resolve s)))
               (catch Throwable _ nil))]
    (when (and (var? v) (bound? v) (not (:dynamic (meta v))))
      (let [x @v]
        (when (plain-data? x)
          [x])))))

(defn- member-set
  "The set of scalars a contains? tests against, when the AST names one: a
  set literal, or a def holding one."
  [ctx env ast]
  (case (:op ast)
    :lit (when (and (set? (:val ast)) (every? scalar? (:val ast))) (:val ast))
    ;; of #{} there is nothing to test, and what is looked for may throw
    :set (when (and (seq (:items ast)) (every? #(and (= :lit (:op %)) (scalar? (:val %))) (:items ast)))
           (set (map :val (:items ast))))
    :ref (when-not (or (contains? env (:name ast)) (contains? (:own ctx) (:name ast)))
           (when-let [[x] (constant ctx (:name ast))] (when (and (set? x) (every? scalar? x)) x)))
    nil))

(defn- fresh [ctx base]
  (symbol (str base "%" (swap! (:counter ctx) inc))))

(declare term-of non-throwing?)

(defn- non-throwing-elems?
  "Is element list e built strictly from guaranteed non-throwing items?"
  [e]
  (case (t/head e)
    :enil true
    :econs (and (non-throwing? (nth e 1)) (non-throwing-elems? (nth e 2)))
    :eapp (and (non-throwing-elems? (nth e 1)) (non-throwing-elems? (nth e 2)))
    false))

(defn- non-throwing?
  "Is term t guaranteed to evaluate without throwing?"
  [t]
  (or (symbol? t)
      (contains? #{:lit :nil :fn :cfn :dfn} (t/head t))
      (and (= :sq (t/head t)) (non-throwing-elems? (second t)))))

(declare always-read?)

(defn- always-read-bindings?
  "Does evaluating sequential bindings followed by body always read outer local b?"
  [b bindings body]
  (loop [bs bindings]
    (if-let [[lb init] (first bs)]
      (cond
        (always-read? b init) true
        (= b (strip-meta lb)) false
        :else (recur (next bs)))
      (always-read? b body))))

(defn- always-read?
  "Does evaluating AST node ast read local b on every path: b itself, a
  test of an if, an argument of a call, a binding's init, or both branches
  of an if?  A fn literal's body is not run where it is written."
  [b ast]
  (case (:op ast)
    :ref (= b (:name ast))
    :if (or (always-read? b (:test ast))
            (and (always-read? b (:then ast)) (always-read? b (:else ast))))
    :invoke (or (always-read? b (:fn ast)) (some #(always-read? b %) (:args ast)))
    (:let :loop) (always-read-bindings? b (:bindings ast) (:body ast))
    :do (or (some #(always-read? b %) (:stmts ast)) (always-read? b (:ret ast)))
    (:vec :vector :set) (boolean (some #(always-read? b %) (:items ast)))
    :map (boolean (some #(always-read? b %) (concat (:keys ast) (:vals ast))))
    ;; a case runs its scrutinee first, or reads b in every clause
    :case (or (always-read? b (:scrut ast))
              (and (some? (:default ast)) (always-read? b (:default ast))
                   (every? #(always-read? b (:body %)) (:clauses ast))))
    :recur (boolean (some #(always-read? b %) (:args ast)))
    false))

(defn- strictly
  "body, after init has run: (strict init body), or body when init is
  guaranteed not to throw."
  [init body]
  (if (non-throwing? init)
    body
    [:call 'writ.prove.term/strict init body]))

(defn- call-head
  "How a call's head is read: [:local term], [:own qualified], [:core sym]."
  [ctx env s]
  (cond
    (contains? env s) [:local (get env s)]
    (contains? (:own ctx) s) [:own (get (:own ctx) s)]
    ;; writ's own =, with NaN the same as NaN
    (contains? '#{same writ.spec/same writ.prove.term/same} s) [:core 'writ.prove.term/same]
    ;; a Closed record's predicate: a map with no keys but these
    (contains? '#{writ.spec/closed? writ.spec.prop/closed? writ.prove.term/closed?} s)
    [:core 'writ.prove.term/closed?]
    (and (contains? #{nil "clojure.core"} (namespace s))
         (contains? core-fns (symbol (name s)))) [:core (symbol (name s))]
    ;; the set operations, as the prover reads sets: by membership
    (and (= "clojure.set" (namespace s)) (contains? '#{intersection union difference} (symbol (name s))))
    [:core (symbol (str "set-" (name s)))]
    :else nil))

(defn- case-term [ctx env {:keys [scrut clauses default]}]
  (let [s (term-of ctx env scrut)
        test-of (fn [c] [:call '= s (t/value->term c)])]
    (reduce (fn [else {:keys [test body]}]
              (let [cs (if (seq? test) test [test])
                    cond-term (reduce (fn [acc c] [:if (test-of c) [:lit true] acc])
                                      [:lit false] (reverse cs))]
                [:if cond-term (term-of ctx env body) else]))
            (if default (term-of ctx env default) [:bottom])
            (reverse clauses))))

(defn- record-vector-deps! [ctx deps]
  (when (and (seq deps) (:vector-used ctx))
    (swap! (:vector-used ctx) into deps)))

(defn- core-call-term
  "A call of clojure.core's v on args."
  [ctx v args]
  (let [a (first args)]
    (cond
      (contains? vector-fns v) (with-meta (into [:call v] args) {::vector true})
      ;; conj and into add at the end of a vector: to the
      ;; model, its elements then theirs.  conj onto anything else (a set, a
      ;; list) is a call, which symbolic evaluation reads by the value's shape
      (and (= 'conj v) (seq (rest args)))
      (if-let [deps (vector-deps a)]
        (do (record-vector-deps! ctx deps)
            [:sq (reduce (fn [e x] [:eapp e [:econs x t/enil]]) [:elems a] (rest args)) :vector])
        (into [:call v] args))
      (and (= 'into v) (= 2 (count args)))
      (if-let [deps (vector-deps a)]
        (do (record-vector-deps! ctx deps)
            [:sq [:eapp [:elems a] [:elems (second args)]] :vector])
        (into [:call v] args))
      :else (into [:call v] args))))

(defn- constant-call-term
  "A call of a name that is neither a local, an own fn nor core's: a def
  of a map or a set, called as a fn, is a lookup."
  [ctx env f args]
  (if-let [[x] (when-not (contains? env (:name f)) (constant ctx (:name f)))]
    (if (and (or (map? x) (set? x)) (<= 1 (count args) 2))
      (into [:call 'get (t/value->term x)]
            args)
      (outside! (str "`" (:name f) "`")))
    (outside! (str "`" (:name f) "`"))))

(defn- invoke-term [ctx env f args]
  (case (:op f)
    :ref (let [[k v] (call-head ctx env (:name f))]
           (case k
             :local (into [:ap v] args)
             :own (into [:app v] args)
             :core (core-call-term ctx v args)
             (constant-call-term ctx env f args)))
    :fn (into [:ap (term-of ctx env f)] args)
    ;; (:k m) and (:k m default) are lookups
    :lit (if (and (keyword? (:val f)) (<= 1 (count args) 2))
           (into [:call 'get (first args) [:lit (:val f)]] (rest args))
           (outside! "calling a computed value"))
    (outside! "calling a computed value")))

(defn- self-calls-without
  "t with each call of loop q, which takes n bindings then m closed-over
  locals, passing only the locals at the indexes in kept."
  [q n m kept t]
  (let [f #(self-calls-without q n m kept %)]
    (cond
      (not (vector? t)) t
      (contains? #{:lit :nil :enil :bottom :cfn :dfn} (t/head t)) t
      (= :lin (t/head t)) [:lin (second t) (mapv (fn [[a k]] [(f a) k]) (nth t 2))]
      (and (= :app (t/head t)) (= q (second t)) (= (+ 2 n m) (count t)))
      (into [:app q] (concat (map f (take n (drop 2 t)))
                             (keep-indexed #(when (kept %1) (f %2)) (drop (+ 2 n) t))))
      (contains? #{:call :app} (t/head t)) (into [(first t) (second t)] (map f) (drop 2 t))
      :else (with-meta (into [(first t)] (map f) (rest t)) (meta t)))))

(defn- core-call?
  "Is ast a call of clojure.core's f with arguments matching args, each
  a node to be equal to or a predicate on the argument's node?"
  [ast f & args]
  (and (= :invoke (:op ast)) (= :ref (:op (:fn ast)))
       (= f (symbol (name (:name (:fn ast)))))
       (contains? #{nil "clojure.core"} (namespace (:name (:fn ast))))
       (= (count args) (count (:args ast)))
       (every? true? (map (fn [a x] (if (fn? a) (boolean (a x)) (= a x))) args (:args ast)))))

(defn- destructured
  "The value a map destructure takes apart: its expansion tests (seq? x),
  builds a map from x's pairs when it is one, and is x itself when it is
  not.  x's AST node, or nil.  Only that expansion matches: another test
  of seq? says something of its own."
  [ast]
  (let [t (:test ast), x (first (:args t)), th (:then ast)]
    (when (and (= :ref (:op x))
               (core-call? t 'seq? x)
               (= x (:else ast))
               (= :if (:op th))
               (core-call? (:test th) 'next x)
               (= :if (:op (:then th)))
               (core-call? (:test (:then th)) 'odd? #(core-call? % 'count x))
               (= :if (:op (:else th)))
               (core-call? (:test (:else th)) 'seq x))
      x)))

(defn- arg-term
  "An argument of a call.  A fn literal the prover cannot read -- it
  conjes onto an accumulator not known to be a vector -- is an unknown fn
  of the locals it closes over, so the call is still read: (reduce f init
  []) is init whatever f is, and a law proved for any such fn holds for
  this one.  The same literal at the same locals is the same fn."
  [ctx env a]
  (if (= :fn (:op a))
    (try (term-of ctx env a)
         (catch clojure.lang.ExceptionInfo ex
           (if (outside-reason ex)
             (let [captured (sort-by str (filter #(contains? env %) (distinct (tree-seq coll? seq (:form a)))))]
               (into [:ap (fresh ctx "u")] (map #(get env %) captured)))
             (throw ex))))
    (term-of ctx env a)))

(defn- lit-term [v]
  (cond (nil? v) t/tnil
        (and (seq? v) (empty? v)) [:sq t/enil :seq]
        (sequential? v) (t/value->term v)
        (and (set? v) (plain-data? v)) (t/value->term v)
        (and (map? v) (plain-data? v)) (t/value->term v)
        (coll? v) (outside! (str "the literal " (pr-str v)))
        :else [:lit v]))

(defn- ref-term [ctx env s]
  (cond (contains? env s) (get env s)
        (and (not (contains? (:own ctx) s))
             (contains? #{nil "clojure.core"} (namespace s))
             (contains? value-fns (symbol (name s))))
        [:cfn (symbol (name s))]
        (contains? (:own ctx) s) [:dfn (get (:own ctx) s)]
        (call-head ctx env s)
        (outside! (str "`" s "` passed as a value"))
        :else (if-let [[x] (constant ctx s)]
                (t/value->term x)
                (outside! (str "the name `" s "`")))))

(defn- if-term [ctx env ast]
  (if-let [x (destructured ast)]
    ;; a map destructure: on a seq it builds a map from the seq's
    ;; pairs, which the prover does not model, and anything else it
    ;; takes as it is; on a map, seq? is false and only x is left
    (let [xt (term-of ctx env x)]
      [:if [:call 'seq? xt] [:call 'writ.prove.term/map-of-seq xt] xt])
    [:if (term-of ctx env (:test ast)) (term-of ctx env (:then ast)) (term-of ctx env (:else ast))]))

;; a statement, and a binding, is evaluated before the body, used or not:
;; its throws are the body's.  A binding is read where it is used, and
;; (strict init body) keeps that it ran
(defn- do-term [ctx env ast]
  (reduce (fn [body st] (strictly (term-of ctx env st) body))
          (term-of ctx env (:ret ast)) (reverse (:stmts ast))))

(defn- let-term [ctx env ast]
  (let [bs (vec (:bindings ast))
        [env* inits] (reduce (fn [[e is] [b init]]
                               (when-not (symbol? b) (outside! (str "the binding form " (pr-str b))))
                               (let [b (strip-meta b)
                                     t (term-of ctx e init)]
                                 [(assoc e b t) (conj is [b t])]))
                             [env []] bs)
        n (count bs)]
    ;; a binding read on every path through its remaining bindings and body
    ;; runs there anyway; stop if a later binding in the same let shadows it
    (reduce (fn [body idx]
              (let [[b i] (nth inits idx)]
                (if (always-read-bindings? b (subvec bs (inc idx)) (:body ast))
                  body
                  (strictly i body))))
            (term-of ctx env* (:body ast))
            (range (dec n) -1 -1))))

(defn- fn-term [ctx env ast]
  (when (:name ast) (outside! "a named local fn"))
  (let [ps (:params ast)]
    (when (or (some #(= '& %) ps) (not (every? symbol? ps)))
      (outside! "a variadic or destructuring fn"))
    (let [ps* (mapv (fn [_] (fresh ctx "p")) ps)]
      ;; a recur inside a fn literal would target the fn
      [:fn ps* (term-of (dissoc ctx :recur-target) (merge env (zipmap (map strip-meta ps) ps*)) (:body ast))])))

(defn- loop-source
  "A loop on its own, as a fn of what its bindings start at and of frees,
  the locals it reads: {:params :body}."
  [ast frees]
  (let [starts (mapv #(symbol (str "start%" %)) (range (count (:bindings ast))))]
    {:params (into starts frees)
     :body (assoc ast :bindings (mapv (fn [[b _] s] [b {:op :ref :name s}]) (:bindings ast) starts))}))

(defn- loop-term [ctx env ast]
  (let [current (or (:current ctx) (outside! "a loop outside a defn"))
        bs (:bindings ast)
        _ (when-not (every? (comp symbol? first) bs) (outside! "a destructuring loop binding"))
        ;; a loop binding's init sees the bindings before it
        [inits _] (reduce (fn [[acc e] [b init]]
                            (let [b (strip-meta b)
                                  v (term-of ctx e init)] [(conj acc v) (assoc e b v)]))
                          [[] env] bs)
        names (mapv (comp strip-meta first) bs)
        frees (vec (sort-by str (remove (set names) (keys env))))
        q (symbol (namespace current) (str (name current) "$loop" (swap! (:counter ctx) inc)))
        ps (mapv (fn [_] (fresh ctx "l")) names)
        fps (mapv (fn [_] (fresh ctx "c")) frees)
        body (term-of (assoc ctx :recur-target [q fps])
                      (merge env (zipmap frees fps) (zipmap names ps))
                      (:body ast))
        ;; the loop takes only the locals its body reads: one it
        ;; merely passes on to its own recur is left out, so a call
        ;; of the loop names only what its result depends on
        used (t/vars (self-calls-without q (count names) (count fps) #{} body))
        kept (set (keep-indexed (fn [j fp] (when (contains? used fp) j)) fps))
        body (self-calls-without q (count names) (count fps) kept body)]
    (swap! (:extra ctx) assoc q {:params (into ps (keep-indexed #(when (kept %1) %2) fps))
                                 :body body :recursive? true
                                 :source (loop-source ast (keep-indexed #(when (kept %1) %2) frees))})
    (into [:app q] (concat inits (keep-indexed #(when (kept %1) (get env %2)) frees)))))

(defn- recur-term [ctx env ast]
  (if-let [[q fr] (:recur-target ctx)]
    (into [:app q] (concat (map #(term-of ctx env %) (:args ast)) fr))
    (outside! "recur outside a loop")))

(defn- call-term [ctx env ast]
  (let [f (:fn ast)
        members (when (and (= :ref (:op f)) (= 2 (count (:args ast)))
                           (= [:core 'contains?] (call-head ctx env (:name f))))
                  (member-set ctx env (first (:args ast))))]
    (if members
      ;; membership in a set of scalars is an = against each, in
      ;; an order fixed by the values so a term is always the same
      (let [x (term-of ctx env (second (:args ast)))]
        (reduce (fn [else m] [:if [:call '= x (t/lit m)] [:lit true] else])
                [:lit false] (reverse (t/sort-printed members))))
      (invoke-term ctx env f (mapv #(arg-term ctx env %) (:args ast))))))

(defn term-of
  "The term for a lowered AST node.  env maps local names to terms."
  [ctx env ast]
  (case (:op ast)
    :lit (lit-term (:val ast))
    :ref (ref-term ctx env (:name ast))
    :if (if-term ctx env ast)
    :do (do-term ctx env ast)
    :let (let-term ctx env ast)
    :fn (fn-term ctx env ast)
    :loop (loop-term ctx env ast)
    :recur (recur-term ctx env ast)
    :invoke (call-term ctx env ast)
    ;; a vector literal says it is a vector, for vector?; the rest of the
    ;; prover reads it as any sequence
    :vec (t/seq-term (mapv #(term-of ctx env %) (:items ast)) :vector)
    :set (into [:call 'hash-set] (map #(term-of ctx env %) (:items ast)))
    ;; a map literal keeps its keys in the order written, as on Jolt (an
    ;; array map), and past 64 of them in hash order
    :map (into [:call (if (< 64 (count (:keys ast))) 'hash-map 'array-map)]
               (mapcat (fn [k v] [(term-of ctx env k) (term-of ctx env v)])
                       (:keys ast) (:vals ast)))
    :case (case-term ctx env ast)
    (outside! (str "`" (name (:op ast)) "`"))))

(defn- lowered
  "A Clojure form's AST, with `locals` and ctx's own names bound."
  [ctx locals form]
  (binding [l/*locals* (into (set locals) (keys (:own ctx)))]
    (l/lower form)))

(defn- ast-term
  "The term for the AST of a form, with `locals` bound to themselves; those
  in (:vector-locals ctx) are known to be vectors."
  [ctx locals ast]
  (let [locals (mapv strip-meta locals)]
    (binding [l/*locals* (into (set locals) (keys (:own ctx)))]
      (term-of ctx (into {} (map (fn [x] [x (if (contains? (:vector-locals ctx) x)
                                              (with-meta x {::vector-deps #{x}})
                                              x)]))
                         locals)
               ast))))

(defn lower-term
  "The term for a Clojure form, as ast-term reads it."
  [ctx locals form]
  (ast-term ctx locals (lowered ctx locals form)))

(defn- vector-params
  "The parameters of fn q its signature says are vectors."
  [ctx q params]
  (let [tys (get-in ctx [:sigs q :params])]
    (set (keep (fn [[p ty]] (when (and (seq? ty) (= 'Vec (first ty))) (strip-meta p)))
               (map vector params tys)))))

(defn- defn-parts [f]
  (let [[_ nm & tail] f
        tail (if (string? (first tail)) (rest tail) tail)
        tail (if (map? (first tail)) (rest tail) tail)]
    {:name nm :params (first tail) :body (rest tail)}))

(defn- with-mutual-recursion
  "defs with each def that calls itself through others :recursive? too,
  so it is unfolded with the same bounds as one that calls itself, and
  its :group, the defs it calls that call it back, whose calls in its
  body are held as its own are."
  [defs]
  (let [calls (into {} (for [[q d] defs :when (:body d)]
                         [q (set (keep #(when (and (= :app (t/head %)) (contains? defs (second %))) (second %))
                                       (t/subterms (:body d))))]))
        reaches? (fn [from to]
                   (loop [todo (vec (calls from)), seen #{}]
                     (if-let [m (peek todo)]
                       (or (= m to) (recur (into (pop todo) (remove seen (calls m))) (conj seen m)))
                       false)))]
    (into {} (for [[q d] defs
                   :let [group (when (:body d)
                                 (set (filter #(and (not= % q) (reaches? q %) (reaches? % q)) (keys calls))))]]
               [q (cond-> d
                    (seq group) (assoc :recursive? true :group group))]))))

(defn- plain-params
  "A destructured parameter list rewritten as plain positional symbols
  bound in a leading let; unchanged when already plain or variadic."
  [params body]
  (if (and (vector? params) (not (some #{'&} params)) (not-every? symbol? params))
    (let [ps (vec (map-indexed #(if (symbol? %2) (strip-meta %2) (symbol (str "p__" %1))) params))]
      [ps (list (list* 'let (vec (mapcat (fn [p q] (when-not (= p q) [p q])) params ps))
                       body))])
    [(if (vector? params) (mapv strip-meta params) params) body]))

(defn- translate-defn
  "Translate one defn form in ns to its prover def map or {:outside reason}."
  [ctx {:keys [ns q name params body]}]
  (try
    (when-not (and (vector? params) (every? symbol? params) (not (some #{'&} params)))
      (outside! (str "the parameters of `" name "`")))
    (let [params (mapv strip-meta params)
          ast (lowered ctx params (if (= 1 (count body)) (first body) (cons 'do body)))
          used (atom #{})
          b (ast-term (assoc ctx :current q :recur-target [q []] :ns ns
                             :vector-locals (vector-params ctx q params)
                             :vector-used used)
                      params ast)
          vp @used]
      (cond-> {:params params :body b :source {:params params :body ast}
               :recursive? (boolean (some #(and (= :app (t/head %)) (= q (second %)))
                                          (t/subterms b)))}
        (seq vp) (assoc :vector-params vp)))
    (catch clojure.lang.ExceptionInfo e
      (cond
        (outside-reason e) {:outside (outside-reason e)}
        ;; a form writ.lower rejects, such as a destructuring fn
        ;; literal, is outside the prover too
        (:writ/error (ex-data e)) {:outside (str "`" name "`: " (ex-message e))}
        :else (throw e)))))

(defn defs-of
  "Translate every defn in `forms` (the source of namespace `ns-sym`) into
  {qualified-name {:params :body :recursive? :source}}, :source its params
  and lowered body, or {:outside reason} for one the prover cannot read.
  own maps each name the forms may call
  (qualified and unqualified) to its qualified name."
  [ctx ns-sym forms]
  (with-mutual-recursion
    (merge
      (into {}
            (for [f forms
                  :when (and (seq? f) (contains? '#{defn defn-} (first f)))
                  :let [{:keys [name params body]} (defn-parts f)
                        [params body] (plain-params params body)
                        q (symbol (str ns-sym) (str name))]]
              [q (translate-defn ctx {:ns ns-sym :q q :name name :params params :body body})]))
      ;; the loops the defns contain, each its own recursive definition
      @(:extra ctx))))

(defn own-names
  "name -> qualified name for the defns of each [ns-sym forms] pair, under
  both the plain and the qualified name."
  [pairs]
  (into {}
        (for [[ns-sym forms] pairs
              f forms
              :when (and (seq? f) (contains? '#{defn defn-} (first f)))
              :let [n (second f) q (symbol (str ns-sym) (str n))]
              k [n q]]
          [k q])))

(defn context [own] {:own own :counter (atom 0) :extra (atom {})})
