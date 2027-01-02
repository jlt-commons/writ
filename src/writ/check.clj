(ns writ.check
  "The annotation checker.

  `check-defn` takes a Clojure `defn` form and enforces:

  * quantities -- every binder is used the way its annotation says: affine
    (`1`) at most once (zero uses is legal weakening), erased (`:zero`)
    never, reusable (`:many`) freely.  Binders are the parameters plus every
    local the body introduces (let/loop bindings and fn parameters), and a
    local may not shadow an earlier binder.

  * termination -- recursion must be marked `^{:writ/descend true}`.  Every
    recursive call, including `recur`, must then descend structurally; or
    by an integer measure read off the fn's own guards, certified at every
    call; or by the explicit lexicographic measure in `:writ/decreases` --
    under writ.spec one outside the linear fragment becomes proof-required
    laws. A tail loop with a `loop-spec`, or whose guard-read measure
    certifies, uses writ.loop's arithmetic obligations; nested loops and
    named local fns always use structural descent.

  * ordering -- with `ok` (the set of names defined earlier in the book), a
    call to an unknown name is rejected: Bend's defs reference earlier names
    only, which rules out mutual recursion.

  Returns `{:ok true}` or throws an ex-info carrying `:writ/error true`."
  (:require [writ.quant :as q]
            [writ.ann :as ann]
            [writ.kind :as kind]
            [writ.lower :as l]
            [writ.measure :as measure]
            [writ.source :as source]
            [writ.termination :as termination]
            [writ.uses :as u]
            [writ.types :as ty]
            [writ.check.ast :refer [fail! qname-of ast-children walk-ast ref?
                                    display gensym? named-fns]]
            [writ.check.descent :refer [test-facts case-clause-facts
                                        check-descent! term-info
                                        group-call-entry group-terminates?
                                        check-nat-preservation!]]))

(def ^:dynamic *affine*
  "When false, the quantity rules (affinity, erasure, reuse, captures and
  overlapping destructures) are skipped.  writ.spec checks plain Clojure,
  which carries no quantity annotations, with this off."
  true)

(def ^:dynamic *descend-all*
  "When true, every defn is checked for descent as if it were marked
  ^{:writ/descend true}.  writ.spec checks plain Clojure with this on."
  false)

(def ^:dynamic *loop-spec-fns*
  "Functions whose tail loop termination is proved by writ.loop rather than
  the structural descent checker."
  #{})

(def ^:dynamic *loop-bound*
  "nil, or a fn of a fn's name to whether its loops' states bound them
  (writ.spec.returns/loop-bound): {:bounded true}, {:why msg} or nil.
  Asked only of a fn whose loop does not descend and has no measure."
  nil)

(def ^:dynamic *bounded-fns*
  "Functions whose loops stop because their states bound them, so their
  loops' recurs need not descend."
  #{})

(def ^:dynamic *decreases-via*
  "Functions whose recursive termination is proved as later ordinary laws."
  #{})

(def ^:dynamic *inferring*
  "True while a guard-read measure is tried: a self-call must then also
  prove its Nat arguments nonnegative itself, as a recur does, rather than
  leave them to the type checker, which a bare check-defn does not run."
  false)

(def ^:dynamic *decreases-obligations*
  "Atom collecting deferred obligations in lowered walk order."
  nil)

(def core-names
  "Names resolvable in clojure.core; invoking them is always in scope."
  (into #{} (map key) (ns-publics 'clojure.core)))

(def core-arities
  "name -> {:min :max} for non-macro clojure.core publics, derived from the
  host's own :arglists at load time (typedclojure checks core call arity
  from its annotations of clojure.core; writ's port reads the host's own
  declarations instead of keeping a hand-rolled table).  A nil :max means
  some arglist is variadic."
  (into {}
        (keep (fn [[k v]]
                (let [m (meta v)]
                  (when (and (:arglists m) (not (:macro m)))
                    (let [forms (map (fn [al]
                                       (let [ri (first (keep-indexed
                                                         (fn [i s] (when (= '& s) i))
                                                         al))]
                                         [(if ri ri (count al)) (boolean ri)]))
                                     (:arglists m))]
                      [(symbol (clojure.core/name k))
                       {:min (apply min (map first forms))
                        :max (when-not (some second forms)
                               (apply max (map first forms)))}])))))
        (ns-publics 'clojure.core)))

(defn- required? [observed declared]
  (case declared
    :0 (= observed q/q0)
    :1 (not= observed q/qw)
    :w true))

(def ^:private destructure-temp?
  "Compiler-generated binders are not the programmer's: destructure's G__123
  temps and auto-gensyms like if-let's temp__5__auto are read several times
  by the generated code, so they carry :w, not the default affine.  Older Jolt
  names them temp__5__auto, newer ones temp__5__auto__ as Clojure does."
  (let [pat (re-pattern "(?:^G__\\d+|__auto(?:__)?)(?:__\\d+)?$")]
    (fn [n] (boolean (and (symbol? n) (re-find pat (name n)))))))

(defn- count-str [qq]
  (case qq :0 "0 times" :1 "once" :w "more than once"))

;; --- quantities ----------------------------------------------------------

(defn- binder-syms
  "Every local binder the body introduces, in walk order: let/loop bindings
  and fn parameters, metadata included."
  [ast]
  (let [acc (atom [])]
    (walk-ast ast (fn [n]
                    (case (:op n)
                      (:let :loop) (doseq [[b _] (:bindings n)]
                                     (swap! acc into (l/binding-names b)))
                      :fn (doseq [p (remove nil? (:params n))] (swap! acc conj p))
                      nil)))
    @acc))

(declare check-param-dups)

(defn- check-quantities
  [nm params raw-ast body-ast]
  ;; binder discipline runs on the raw (pre-uniquify) AST, where names are
  ;; what the programmer wrote: shadowing and duplicates are theirs to fix
  (let [pnames (set (map qname-of params))]
    (doseq [b (binder-syms raw-ast)]
      (when (contains? pnames (qname-of b))
        (fail! "`" b "` in `" nm "` shadows a parameter")))
    (walk-ast raw-ast
              (fn [n]
                (cond
                  (= :fn (:op n)) (check-param-dups nm (remove nil? (:params n)))
                  (contains? #{:let :loop} (:op n))
                  ;; destructure rebinds its own G__ temporaries in sequence;
                  ;; only names the programmer wrote are theirs to keep unique
                  (let [bs (remove destructure-temp?
                                  (mapcat (fn [bb] (l/binding-names (first bb))) (:bindings n)))]
                    (when (not= (count bs) (count (distinct bs)))
                      (fail! "duplicate binder in `" nm "`"))))))
    (let [locals (binder-syms body-ast)
          declared (into {} (map (fn [p] [(qname-of p)
                                          (if (destructure-temp? p) :w (ann/quantity-of p))]))
                         (concat params locals))
          obs (u/uses declared body-ast)]
      (doseq [n (keys declared)]
        (let [d (get declared n)
              observed (get obs n q/q0)]
          (when-not (required? observed d)
            (if (re-find #"__\d+$" (name (display n)))
              (fail! "a macro in `" nm "` uses a binder it made " (count-str observed)
                     ", which writ cannot check; write it without the macro, as "
                     "(for [x (take-while p xs)] ...) for a `for` with `:while`")
              (fail! "`" (display n) "` in `" nm "` is used " (count-str observed)
                     " but is declared " (ann/qname d)))))))))

(defn- check-overlaps
  "Destructuring consumes its source like a match; a pattern whose binders
  overlap (a key read twice, `:as` beside fields) copies the source, which
  is legal only when the source is a reusable binder."
  [nm params raw-ast]
  (let [declared (into {} (map (fn [b] [(qname-of b) (ann/quantity-of b)]))
                       (concat (filter symbol? params) (binder-syms raw-ast)))]
    (doseq [p params]
      (when-let [why (and (coll? p) (l/pattern-overlap p))]
        (when-not (= :w (ann/quantity-of p))
          (fail! "a parameter of `" nm "` destructures into overlapping binders ("
                 why "); that copies it -- mark the pattern ^:many"))))
    (walk-ast raw-ast
      (fn [n]
        (doseq [[init why] (:writ/overlaps n)]
          (when-not (and (symbol? init) (= :w (get declared (qname-of init))))
            (fail! "`" (pr-str init) "` in `" nm "` is destructured into "
                   "overlapping binders (" why "); that copies it -- only a "
                   "reusable (^:many) binder may be copied")))))))

(def duplicating-core
  "Core fns whose result holds a plain argument more than once."
  '#{repeat replicate constantly iterate cycle})

(defn- call-head
  "The fn a call-position ref names when the defn cannot see its body: a
  core or qualified fn, or a free name no param, local or book name binds;
  nil otherwise."
  [{:keys [nm local-fns pset shadow]} f]
  (when (ref? f)
    (let [s (:name f)]
      (cond
        (= "clojure.core" (namespace s)) (symbol (name s))
        (namespace s) s
        (or (contains? local-fns s) (contains? pset s)
            (= (qname-of s) (qname-of nm))
            (and shadow (contains? shadow s))) nil
        :else s))))

(defn- captured
  "The affine binders an fn node reads from outside itself."
  [declared fnode]
  (let [inner (into (set (map qname-of (binder-syms fnode)))
                    (map (fn [f] (qname-of (:name f)))) (named-fns fnode))
        acc (atom #{})]
    (walk-ast fnode (fn [n] (when (and (ref? n)
                                       (not (contains? inner (:name n)))
                                       (= :1 (get declared (:name n))))
                              (swap! acc conj (:name n)))))
    @acc))

(defn- check-capture-arg!
  "One argument a of a call to target, whose core head (if it has one)
  is head."
  [{:keys [nm declared fn-locals]} head target a]
  (let [fnode (cond (= :fn (:op a)) a
                    (ref? a) (get fn-locals (:name a)))]
    (when fnode
      (when-let [c (first (sort (captured declared fnode)))]
        (fail! "`" (display c) "` in `" nm "` is captured by a fn passed to `"
               (display target) "`, which may be called more than once; "
               "mark it ^:many or pass it as an argument")))
    (when (and head (contains? duplicating-core (symbol (name head)))
               (ref? a) (= :1 (get declared (:name a))))
      (fail! "`" (display (:name a)) "` in `" nm "` is passed to `"
             (display head) "`, which copies it; mark it ^:many"))))

(defn- fn-bindings
  "let/loop binders initialized to an fn, in a uniquified AST: name -> fn
  node."
  [body-ast]
  (into {} (keep (fn [[b init]] (when (= :fn (:op init)) [(qname-of b) init])))
        (let [acc (atom [])]
          (walk-ast body-ast (fn [n] (when (contains? #{:let :loop} (:op n))
                                       (swap! acc into (:bindings n)))))
          @acc)))

(defn- check-captures
  "A closure is affine and a core higher-order fn may call its fn argument
  any number of times, so an affine binder captured by a fn passed to one
  is copied (Bend: a template argument must be closed).  Book fns, local
  fns and the defn itself check their own params, so passing a closure to
  them is fine.  A core fn that duplicates a plain argument copies an
  affine binder passed to it."
  [nm params body-ast shadow]
  (let [declared (into {} (map (fn [p] [(qname-of p) (if (destructure-temp? p) :w
                                                         (ann/quantity-of p))]))
                       (concat (filter symbol? params) (binder-syms body-ast)))
        fn-locals (fn-bindings body-ast)
        cx {:nm nm :shadow shadow :declared declared :fn-locals fn-locals
            :pset (set (keys declared))
            :local-fns (into (set (keys fn-locals))
                             (map (fn [f] (qname-of (:name f)))) (named-fns body-ast))}]
    (walk-ast body-ast
      (fn [n]
        (when (= :invoke (:op n))
          (let [f (:fn n)
                head (when-not (= :fn (:op f)) (call-head cx f))
                param-head? (and (ref? f) (contains? (:pset cx) (:name f))
                                 (not (contains? (:local-fns cx) (:name f))))
                target (or head (when param-head? (:name f)))]
            (when target
              (doseq [a (:args n)]
                (check-capture-arg! cx head target a)))))))))

(defn current-ns-names
  "*ns*'s name and :require aliases (alias -> target ns), as normalize-names
  takes them."
  []
  {:name (name (ns-name *ns*))
   :aliases (into {} (map (fn [[a n]] [(name a) (name (ns-name n))])) (ns-aliases *ns*))})

(defn normalize-names
  "Resolve qualified names the way the book's ns would: a name qualified
  with the book's own ns (or an alias of it) is a book-local name, so the
  ordering rule sees it; any other alias resolves to its target ns, so
  c/eval under [clojure.core :as c] is clojure.core/eval.  Quoted data is
  left alone.  The book reads its forms so, and so does a defn checked
  outside one, against the ns it is checked in (current-ns-names): the
  checker takes a qualified name for another namespace's."
  [form {:keys [name aliases]}]
  (letfn [(fix [s]
            (let [ns (namespace s)
                  target (get aliases ns ns)]
              (cond
                (nil? ns) s
                (= target name) (with-meta (symbol (clojure.core/name s)) (meta s))
                (not= target ns) (with-meta (symbol target (clojure.core/name s)) (meta s))
                :else (with-meta (l/host-name s) (meta s)))))
          (walk [f]
            (cond
              (symbol? f) (fix f)
              (and (seq? f) (= 'quote (first f))) f
              (seq? f) (with-meta (apply list (map walk f)) (meta f))
              (vector? f) (with-meta (mapv walk f) (meta f))
              (map? f) (into (empty f) (map (fn [[k v]] [(walk k) (walk v)])) f)
              (set? f) (into (empty f) (map walk) f)
              :else f))]
    (walk form)))

;; --- termination ---------------------------------------------------------

(defn- names?
  "Is t a reference to the defn or local fn nm?  A qualified name is another
  namespace's: the book, writ.defn and check-standalone read the defn's own
  ns, or an alias of it, unqualified first (normalize-names)."
  [nm t]
  (and (ref? t) (nil? (namespace (:name t))) (= (qname-of (:name t)) (qname-of nm))))

(defn- self-escape! [nm]
  (fail! "`" nm "` refers to itself as a value; a self-reference must be the "
         "head of a call, where its descent is checked"))

(declare walk-term)

(defn- ast-call [h & args]
  {:op :invoke :fn {:op :ref :name h} :args (vec args)})

(defn- ast-not [ast]
  (ast-call 'not ast))

(defn- case-condition [scrut test]
  (let [consts (if (seq? test) test [test])
        comparisons (mapv #(ast-call '= scrut {:op :lit :val %}) consts)]
    (if (= 1 (count comparisons))
      (first comparisons)
      (apply ast-call 'or comparisons))))

(defn- ast-tail-bags
  "[non-tail-children tail-children] for each AST op.  A `recur` is legal
  only in a tail child (Clojure compiles only tail recursion); a recur in a
  non-tail child is a compile error in Clojure, so it is rejected here too."
  [ast]
  (case (:op ast)
    :if [(vector (:test ast)) [(:then ast) (:else ast)]]
    :do [(vec (:stmts ast)) [(:ret ast)]]
    :let [(mapv second (:bindings ast)) [(:body ast)]]
    :loop [(mapv second (:bindings ast)) [(:body ast)]]
    :fn [nil [(:body ast)]]
    :case [(vector (:scrut ast)) (cond-> (mapv :body (:clauses ast))
                                   (:default ast) (conj (:default ast)))]
    :invoke [(conj (vec (:args ast)) (:fn ast)) nil]
    :recur [(vec (:args ast)) nil]
    :vec [(vec (:items ast)) nil]
    :set [(vec (:items ast)) nil]
    :map [(vec (concat (:keys ast) (:vals ast))) nil]
    [nil nil]))

(defn- frame
  "The loop-frame a binder form pushes: every name it binds, and how many
  source slots a recur must rebind (a destructured binding is one slot)."
  [bs]
  {:names (vec (mapcat (fn [b] (map qname-of (l/binding-names b))) bs))
   :slots (count bs)})

(defn- check-recur-shape
  "The recur frame contract as a shape error, checked before every semantic
  pass.  typed.cljc.analyzer's parse-recur validates tail position and
  arity at parse time, before any analysis; here the arity gate lived in
  the termination walk, which runs after the quantity pass, so a
  wrong-arity recur was masked by an affinity error (a doubled argument
  is also a double use) or by the marking message.  The frame logic is
  identical to walk-term's, only hoisted."
  [nm params ast]
  (let [seed (assoc (frame (filter some? params)) :tries 0)
        walk (fn walk [ast loops tail?]
               (when (= :recur (:op ast))
                 (when-not tail?
                   (fail! "`recur` in `" nm "` must be in tail position"))
                 (let [slots (or (:slots (peek loops))
                                 (count (:names (peek loops))))]
                   (when (not= (count (:args ast)) slots)
                     (fail! "`recur` in `" nm "` rebinds " slots
                            " value(s) but is passed " (count (:args ast))))))
               (let [[nt t] (ast-tail-bags ast)
                     loops-t (case (:op ast)
                               :loop (conj loops (frame (map first (:bindings ast))))
                               :fn   (conj loops (frame (filter some? (:params ast))))
                               loops)]
                 (doseq [c (distinct (remove nil? nt))] (walk c loops false))
                 (doseq [c (distinct (remove nil? t))] (walk c loops-t true))))]
    (walk ast [seed] true)))

(defn- check-measured!
  "A self-call or recur under declared measures: deferred to laws under
  decreases-via, else certified here."
  [ctx self args recur?]
  (let [{:keys [measures self-params info path requires]} ctx]
    (if (:decreases-via? ctx)
      (termination/defer! self {:measures measures :params self-params :args args
                                :info info :path path :requires requires
                                :preserve-nats? recur?}
                          *decreases-obligations*)
      (measure/check! {:nm self :measures measures :params self-params :args args
                       :info info :path path :requires requires}
                      (if recur? true *inferring*)))))

(defn- check-recur!
  "A recur must be in tail position, marked, not across a try, rebind its
  frame's slots and descend against that frame."
  [ast ctx {:keys [loops tail? tries facts]}]
  (let [{:keys [nm marked? info]} ctx
        fr (peek loops)
        names (vec (:names fr))
        slots (or (:slots fr) (count names))]
    (when-not tail?
      (fail! "`recur` in `" nm "` must be in tail position"))
    (when-not marked?
      (fail! "`" nm "` recurs through `loop`/`recur`: mark it "
             "^{:writ/descend true} so the recursion is checked to descend"))
    (when (> tries (or (:tries fr) 0))
      (fail! "`recur` in `" nm "` cannot cross a `try`; Clojure compiles it "
             "only inside the try's own loop"))
    (when (not= (count (:args ast)) slots)
      (fail! "`recur` in `" nm "` rebinds " slots " value(s) but is passed "
             (count (:args ast))))
    (cond
      (and (:measures ctx) (:defn? fr))
      (check-measured! ctx nm (:args ast) true)

      (:loop-spec? fr)
      nil

      :else
      (check-descent! {:nm nm :args (:args ast) :names names :facts facts :info info :outer (or (:outer fr) #{})
                       :what (if (and (seq names) (every? gensym? names))
                               (str "a macro's loop in `" nm "`, such as a `doseq`,")
                               (str "`recur` in `" nm "`"))
                       :where (if (:loop? fr) "`loop` bindings" "parameters")}))))

(def ^:dynamic *groups*
  "name -> the names of the fns it is mutually recursive with, itself
  among them, for the fns of a book that call each other."
  {})

(def ^:dynamic *group-calls*
  "An atom the calls inside a mutually recursive group are noted in, as
  {:from f :to g :matrix {[i j] kind}}: kind :strict when argument j of
  the call is a structurally smaller part of f's parameter i, under a
  guard proving it, and :equal when it is that parameter unchanged.
  nil when no book is being checked."
  nil)

(defn- group-member?
  "Is t a reference to a fn in self's mutually recursive group, other
  than self?"
  [self t]
  (and (ref? t) (nil? (namespace (:name t))) (not= (qname-of (:name t)) (qname-of self))
       (contains? (get *groups* (qname-of self)) (qname-of (:name t)))))

(defn- note-group-call!
  "Note a call or defn-level recur from self to callee (self or another member
  of its group): how each argument stands to each of self's parameters."
  [callee args ctx facts]
  (let [{:keys [self self-params info marked?]} ctx]
    (when-not marked?
      (fail! "`" self "` and `" callee "` call each other: mark them ^{:writ/descend true} so "
             "every call between them is checked to descend"))
    (swap! *group-calls* conj
           (group-call-entry {:self self :callee callee :params (vec (filter some? self-params))
                              :args (vec args) :facts facts :info info}))))

(defn check-groups!
  "Each mutually recursive group of a book terminates: some choice of one
  parameter of each fn never grows on a call inside the group -- each
  call passes, there, a structurally smaller part of the caller's or the
  same value -- and shrinks around every cycle between different fns.
  Each fn's own calls still descend by its own rule, which keeps the
  chosen parameter or shrinks it; so no run of calls is endless.
  nparams gives each fn's parameter count."
  [groups calls nparams]
  (doseq [g (distinct (vals groups))]
    (let [members (vec (sort-by str g))
          es (filter #(contains? g (:from %)) calls)]
      (when-not (group-terminates? members es nparams)
        (fail! "`" (first members) "` and `" (second members) "` call each other"
               (when (> (count members) 2) (str ", with `" (clojure.string/join "`, `" (drop 2 members)) "`"))
               ", and no parameter of each never grows on a call between them while shrinking "
               "around every cycle: pass each a structurally smaller part of the caller's "
               "parameter (rest, dec, a destructured field, under a test) or the same value, "
               "and shrink it at least once around every cycle")))))

(defn- check-self-call!
  "A call to `self` must be marked and descend against `self-params`."
  [ast ctx facts]
  (let [{:keys [self self-params marked? info]} ctx]
    (when-not marked?
      (fail! "`" self "` is recursive: mark it ^{:writ/descend true} so every "
             "call is checked to descend"))
    (if (:measures ctx)
      (check-measured! ctx self (:args ast) false)
      (check-descent! {:nm self :args (:args ast) :names (mapv qname-of (filter some? self-params))
                       :facts facts :info info :outer (or (:self-outer ctx) #{})}))))

(defn- inner-loops
  "The loop frames under ast: a loop or fn pushes its own recur frame,
  recording :outer as the bindings strictly outside that frame."
  [ast loops ctx tries]
  (let [outer (or (:in-scope ctx) #{})]
    (case (:op ast)
      :loop (conj loops (assoc (frame (map first (:bindings ast)))
                               :tries tries :loop? true :outer outer
                               :loop-spec? (or (identical? ast (:loop-spec-ast ctx))
                                               (contains? *bounded-fns* (:nm ctx)))))
      :fn   (conj loops (assoc (frame (filter some? (:params ast)))
                               :tries tries :outer outer))
      loops)))

(defn- case-default-condition
  "The path condition of a case's default: no clause's constant matched."
  [ast]
  (ast-not (case-condition (:scrut ast)
                           (mapcat #(let [t (:test %)] (if (seq? t) t [t]))
                                   (:clauses ast)))))

(defn- walk-case [ast ctx {:keys [loops loops-t tail? facts stop go]}]
  (go (:scrut ast) {:loops loops :tail? false :facts facts})
  (doseq [cl (:clauses ast)]
    (go (:body cl) {:loops loops-t :tail? tail? :facts (into facts (case-clause-facts ast cl (:info ctx) stop))
                    :path (conj (:path ctx) [(case-condition (:scrut ast) (:test cl)) true])}))
  (go (:default ast) {:loops loops-t :tail? tail? :facts facts :path (conj (:path ctx) [(case-default-condition ast) true])}))

(defn- walk-bindings [ast ctx {:keys [loops loops-t tail? facts go]}]
  (let [[sc lb] (reduce (fn [[s l] [b init]]
                          (go init {:loops loops :tail? false :facts facts :scope s :locals l})
                          (let [bs (map qname-of (l/binding-names b))] [(into s bs) (into l bs)]))
                        [(or (:in-scope ctx) #{}) (or (:local-binders ctx) #{})] (:bindings ast))]
    (go (:body ast) {:loops loops-t :tail? (or (= :loop (:op ast)) tail?) :facts facts :scope sc :locals lb})))

(defn- walk-fn [ast ctx {:keys [loops-t facts go]}]
  (let [ps (mapcat #(map qname-of (l/binding-names %)) (filter some? (:params ast)))
        add #(cond-> (into (or % #{}) ps) (:name ast) (conj (qname-of (:name ast))))]
    (when (:name ast)
      (some-> (:named-fn-envs ctx)
              (swap! assoc ast {:outer (or (:in-scope ctx) #{}) :locals (or (:local-binders ctx) #{})})))
    (go (:body ast) {:loops loops-t :tail? true :facts facts :scope (add (:in-scope ctx)) :locals (add (:local-binders ctx))})))

(defn- walk-term-children
  "Walk ast's children, each with the frames, facts, path condition and
  enclosing scope its position gives it."
  [ast ctx {:keys [loops tail? tries facts]} self?]
  (let [stop (into (set (map qname-of (filter some? (:self-params ctx)))) (mapcat :names) loops)
        [ft fe] (when (= :if (:op ast)) (test-facts (:test ast) (:info ctx) stop))
        loops-t (inner-loops ast loops ctx tries)
        tries* (if (:writ/try? ast) (inc tries) tries)
        go (fn [c {:keys [loops tail? facts path scope locals]}]
             (when (map? c)
               (walk-term c (cond-> ctx path (assoc :path path) scope (assoc :in-scope scope) locals (assoc :local-binders locals))
                          {:loops loops :tail? tail? :tries tries* :facts facts})))
        step {:loops loops :loops-t loops-t :tail? tail? :facts facts :stop stop :go go}]
    (case (:op ast)
      :case (walk-case ast ctx step)
      :if (do (go (:test ast) {:loops loops :tail? false :facts facts})
              (go (:then ast) {:loops loops-t :tail? tail? :facts (into facts ft) :path (conj (:path ctx) [(:test ast) true])})
              (go (:else ast) {:loops loops-t :tail? tail? :facts (into facts fe) :path (conj (:path ctx) [(:test ast) false])}))
      (:let :loop) (walk-bindings ast ctx step)
      :fn (walk-fn ast ctx step)
      :invoke (do (when-not (self? (:fn ast)) (go (:fn ast) {:loops loops :tail? false :facts facts}))
                  (doseq [a (:args ast)] (go a {:loops loops :tail? false :facts facts})))
      (let [[nt t] (ast-tail-bags ast)]
        (doseq [c (distinct (remove nil? nt))] (go c {:loops loops :tail? false :facts facts}))
        (doseq [c (distinct (remove nil? t))] (go c {:loops loops-t :tail? tail? :facts facts}))))))

(defn- walk-term
  "Walk a body under its loop frames and the facts its branch tests prove.
  A recur must be in tail position, marked, not across a try, and descend
  against its own frame; a call to `self` must be marked and descend
  against `self-params`; `self` anywhere else is an escaping value."
  [ast ctx {:keys [loops facts] :as st}]
  (let [self (:self ctx)
        self? #(names? self %)
        member? #(group-member? self %)]
    (when (and (self? ast)) (self-escape! self))
    ;; a fn of the group passed as a value may be called back where no
    ;; call is seen: the group's calls are checked only where they are
    (when (member? ast)
      (fail! "`" (qname-of (:name ast)) "` is used as a value in `" self "`, which it calls "
             "back: writ checks fns that call each other only where they are called"))
    (when (= :recur (:op ast))
      (check-recur! ast ctx st)
      (when (and *group-calls* (:defn? (peek loops)) (contains? *groups* (qname-of self)))
        (note-group-call! (qname-of self) (:args ast) ctx facts)))
    (when (and (= :invoke (:op ast)) (self? (:fn ast)))
      (check-self-call! ast ctx facts))
    (when (and *group-calls* (= :invoke (:op ast)) (or (self? (:fn ast)) (member? (:fn ast)))
               (contains? *groups* (qname-of self)))
      (note-group-call! (qname-of (:name (:fn ast))) (:args ast) ctx facts))
    (walk-term-children ast ctx st (some-fn self? member?))))

(defn- linear-measures?
  "Whether the measures read in the solver's linear integer fragment; any
  other error in them is the user's to see."
  [measures params info]
  (try (measure/validate! measures params info) true
       (catch clojure.lang.ExceptionInfo e
         (if (:measure/unsupported (ex-data e)) false (throw e)))))

(declare check-termination*)

(defn- infer-measures
  "The first guard-read measure under which every self-call of nm
  provably decreases, or nil. Only the linear solver is consulted, so an
  inferred measure is as certain as a declared one."
  [nm params body-ast {:keys [tenv] :as opts}]
  (when (some #(#{'Nat 'Int} (ty/binder-type % tenv)) (remove #{'&} (filter some? params)))
    (binding [*decreases-via* #{} *decreases-obligations* nil *inferring* true]
      (some (fn [ms]
              (try (check-termination* nm params body-ast (assoc opts :measures ms))
                   ms
                   (catch clojure.lang.ExceptionInfo _ nil)))
            (termination/guard-measures body-ast)))))

(declare check-termination)

(defn- bounded-or-fail
  "When nm's loop does not descend (error e) and no measure is read off
  its guard: checked again with its loops bounded by their states, when
  *loop-bound* says they are; else e, saying why not."
  [e nm params body-ast opts]
  (let [b (when (and *loop-bound* (not (contains? *bounded-fns* nm))) (*loop-bound* nm))]
    (if (:bounded b)
      (binding [*bounded-fns* (conj *bounded-fns* nm)]
        (check-termination nm params body-ast opts))
      (throw (ex-info (str (ex-message e) (when (:why b) (str "; " (:why b)))
                           "; or give it a :decreases measure (in the fn's `ann`, or a `loop-spec` for a `loop`)")
                      (ex-data e))))))

(defn- check-termination
  "opts: :marked?, :shadow, :tenv, and the declared :measures and
  :requires, if any."
  [nm params body-ast opts]
  (if (nil? (:measures opts))
    (try
      (check-termination* nm params body-ast opts)
      (catch clojure.lang.ExceptionInfo e
        (when-not (and (:writ/error (ex-data e)) (re-find #"does not descend" (ex-message e)))
          (throw e))
        (when-not (infer-measures nm params body-ast opts)
          (bounded-or-fail e nm params body-ast opts))))
    (check-termination* nm params body-ast opts)))

(defn- filter-const-opts [opts shadowed]
  (reduce (fn [m k] (if (contains? m k) (update m k #(reduce disj (or % #{}) shadowed)) m))
          opts [:const-nats :const-ints :const-defs]))

(defn- check-termination*
  [nm params body-ast {:keys [marked? shadow measures requires] :as opts}]
  (let [info (assoc (term-info params body-ast shadow opts)
                    :nat-used (atom #{}) :int-used (atom #{}) :finite-used (atom #{}) :nat-calls (atom []))
        top-outer (:const-defs info)
        top-locals (set (mapcat #(map qname-of (l/binding-names %)) (filter some? params)))
        named-envs (atom {})
        via? (or (contains? *decreases-via* nm)
                 (and measures *decreases-obligations* (not (linear-measures? measures (filter some? params) info))))]
    (when (and measures (not via?)) (measure/validate! measures (filter some? params) info))
    (walk-term body-ast
               {:nm nm :self nm :self-params params :marked? marked? :info info
                :self-outer top-outer :in-scope (into top-outer top-locals) :local-binders top-locals
                :named-fn-envs named-envs :measures measures :requires requires :path []
                :decreases-via? via? :loop-spec-ast (when (contains? *loop-spec-fns* nm) body-ast)}
               {:loops [(assoc (frame (filter some? params)) :tries 0 :defn? true :outer top-outer)] :tail? true :tries 0 :facts #{}})
    (check-nat-preservation! info)
    (doseq [f (named-fns body-ast)]
      (let [fps (set (mapcat #(map qname-of (l/binding-names %)) (filter some? (:params f))))
            fname (qname-of (:name f))
            {:keys [outer locals]} (get @named-envs f {:outer top-outer :locals #{}})
            fouter (reduce disj outer (conj fps fname))
            flocals (conj locals fname)
            finfo (assoc (term-info (:params f) (:body f) (into (set shadow) flocals) (filter-const-opts opts flocals))
                         :nat-used (atom #{}) :int-used (atom #{}) :finite-used (atom #{}) :nat-calls (atom []))]
        (walk-term (:body f)
                   {:nm fname :self (:name f) :self-params (:params f) :self-outer fouter
                    :in-scope (into fouter fps) :local-binders (into flocals fps) :marked? true :info finfo}
                   {:loops [(assoc (frame (filter some? (:params f))) :tries 0 :outer fouter)] :tail? true :tries 0 :facts #{}})
        (check-nat-preservation! finfo)))))

(defn ends?
  "Whether each call of fns, a fn that calls itself or loops, or the fns
  of one mutually recursive group, ends, as far as their calls of each
  other go: by the descent rule, or a measure read off their guards,
  under no spec.  Each fn is {:name :params :body}, its body lowered, and
  ends at arguments of the types its params are tagged with, of any type
  where they have none.  shadow holds the names that hide clojure.core's."
  [fns shadow]
  (let [group (set (map (comp qname-of :name) fns))
        calls (atom [])]
    (binding [*descend-all* true *loop-spec-fns* #{} *loop-bound* nil *bounded-fns* #{}
              *decreases-via* #{} *decreases-obligations* nil *inferring* false
              *groups* (if (next group) (zipmap group (repeat group)) {})
              *group-calls* calls]
      (try
        (doseq [{:keys [name params body]} fns]
          (check-termination name params (l/uniquify body) {:marked? true :shadow shadow}))
        (check-groups! *groups* @calls
                       (into {} (map (juxt (comp qname-of :name) (comp count :params))) fns))
        true
        (catch clojure.lang.ExceptionInfo e
          (if (:writ/error (ex-data e)) false (throw e)))))))

(defn- fn-node-entries
  "let/loop binders initialized to an fn, in a raw AST: [binder fn-node]."
  [ast]
  (let [acc (atom [])]
    (letfn [(walk [a]
              (when (map? a)
                (when (contains? #{:let :loop} (:op a))
                  (doseq [[b init] (:bindings a)]
                    (when (and (symbol? b) (= :fn (:op init)))
                      (swap! acc conj [b init]))))
                (doseq [c (ast-children a)] (walk c))))]
      (walk ast))
    @acc))

(defn- invoked-names
  "Node names invoked anywhere in `ast`, fn boundaries included: a nested
  closure's calls belong to the enclosing binder's call graph."
  [nodes ast]
  (let [acc (atom #{})]
    (letfn [(walk [a]
              (when (map? a)
                (when (and (= :invoke (:op a))
                           (= :ref (:op (:fn a)))
                           (contains? nodes (qname-of (:name (:fn a)))))
                  (swap! acc conj (qname-of (:name (:fn a)))))
                (doseq [c (ast-children a)] (walk c))))]
      (walk ast)
      @acc)))

(defn- check-local-cycles
  "Bend's defs reference earlier names only, so no descent can be checked
  across a cycle: a defn and the local fns it binds must form a call graph
  whose only loops are self-recursions (those run the descent rule).  Runs
  on the raw AST: uniquify renames binders but not the raw cross-fn
  references inside fn bodies, so keys must be the names as written."
  [nm raw-ast]
  (let [nm* (qname-of nm)
        entries (fn-node-entries raw-ast)
        nodes (into #{nm*} (map first) entries)
        edges (into {nm* (invoked-names nodes raw-ast)}
                    (map (fn [[b init]] [b (invoked-names nodes init)]))
                    entries)
        on-path (atom #{})
        visit (fn visit [n]
                (swap! on-path conj n)
                (doseq [m (get edges n)]
                  (if (contains? @on-path m)
                    (when (not= m n)
                      (fail! "`" n "` and `" m "` are mutually recursive in `"
                             nm "`; Bend's defs reference earlier names only, "
                             "so no descent can be checked across a cycle"))
                    (visit m)))
                (swap! on-path disj n))]
    (doseq [n nodes] (visit n))))

;; --- reusable functions (BendTT: + never forms over a function type) ------

(defn- many-binding?
  "Whether a let/loop binder form marks any of its names ^:many."
  [b]
  (some (fn [x] (= :w (ann/quantity-of x))) (l/binding-names b)))

(defn- note-fn-local!
  "Add binder b's names to the fn-locals atom when it is marked ^:many and
  init is an fn, or a copy of a name already known to hold one."
  [fn-locals base b init]
  (let [bs (mapv qname-of (l/binding-names b))]
    (when (many-binding? b)
      (cond
        (= :fn (:op init))
        (swap! fn-locals into bs)

        (ref? init)
        (let [src (qname-of (:name init))]
          (when (or (contains? @fn-locals src)
                    (contains? base src))
            (swap! fn-locals into bs)))))))

(defn- reusable-fn-locals
  "let/loop locals marked ^:many and bound to an fn value, directly or
  through a chain of copies from one of them or from a name in base."
  [body-ast base]
  (let [fn-locals (atom #{})]
    (walk-ast body-ast
              (fn [n]
                (when (contains? #{:let :loop} (:op n))
                  (doseq [[b init] (:bindings n)]
                    (note-fn-local! fn-locals base b init)))))
    @fn-locals))

(defn- check-reusable-params!
  "An untyped reusable fn param; a typed one answers to the Data proof in
  writ.types."
  [nm n]
  (doseq [p (remove nil? (:params n))]
    (when (and (= :w (ann/quantity-of p)) (nil? (ty/binder-type p {}))
               (nil? (:tag (meta p))) (nil? (:writ/type (meta p))))
      (fail! "`" p "` in `" nm "` cannot be reusable (^:many): "
             "a function is never reusable"))))

(defn- check-reusable-bindings! [nm n]
  (doseq [[b init] (:bindings n)]
    (when (and (= :fn (:op init)) (many-binding? b))
      (fail! "`" (first (l/binding-names b)) "` in `" nm
             "` cannot be reusable (^:many): it is bound to a "
             "function, and a function type cannot be reused"))))

(defn- check-applied-reusable! [nm pq fn-locals n]
  (let [callee (when (ref? (:fn n)) (qname-of (:name (:fn n))))
        info (get pq callee)]
    (cond
      ;; an applied untyped parameter is a function; a typed one
      ;; answers to the kind rule, which owns reusable binders
      (and info (= :w (:q info)) (not (:typed? info)))
      (fail! "`" callee "` in `" nm "` cannot be reusable (^:many): "
             "it is applied, and a function is never reusable")

      (contains? fn-locals callee)
      (fail! "`" callee "` in `" nm "` cannot be reusable (^:many): "
             "it is applied, and a function type cannot be reused"))))

(defn- check-fn-reuse
  "A function is never reusable.  Quantity checking alone cannot know a
  binder's kind, so the reuse gate runs here for every binder that does not
  carry a type: a fn parameter marked ^:many, a let/loop local marked ^:many
  and bound to an fn value (directly or through a chain of copies), and a
  reusable parameter that is applied."
  [nm params body-ast]
  (let [pq (into {} (map (fn [p] [(qname-of p)
                                   {:q (ann/quantity-of p)
                                    :typed? (some? (:tag (meta p)))}]))
                     params)
        base (into #{} (comp (remove #(and (some? (:tag (meta %)))
                                           (not (kind/function-type? (:tag (meta %))))))
                              (map qname-of))
                       params)
        fn-locals (reusable-fn-locals body-ast base)]
    (walk-ast body-ast
      (fn [n]
        (case (:op n)
          :fn (check-reusable-params! nm n)
          (:let :loop) (check-reusable-bindings! nm n)
          :invoke (check-applied-reusable! nm pq fn-locals n)
          nil)))))

;; --- ordering ------------------------------------------------------------

(def ^:private nested-def-heads
  "Heads that bind a top-level name. Inside a body they would escape the
  book: a book is never evaluated, so there is no var to create and the
  name would slip past every rule (order, quantity, termination)."
  #{"def" "defn" "defn-" "declare" "defonce" "defmulti" "defmethod" "defmacro"
    "defprotocol" "defrecord" "deftype" "defstruct" "definline" "definterface"})

(defn- case-test-consts
  "The constants one case clause matches: a plain literal, itself; a group
  `(1 2)`, its members; a quoted form, itself (it is one constant).  A bare
  symbol is not a constant -- Clojure rejects it at compile time, and a
  book is never compiled, so writ owns the contract here."
  [nm c]
  (cond
    (seq? c) (if (= 'quote (first c))
               [c]
               (mapcat (fn [m] (case-test-consts nm m)) c))
    (symbol? c) (fail! "case test `" c "` in `" nm "` must be a compile-time "
                       "constant; quote it to compare against the symbol itself")
    :else [c]))

(defn- check-param-dups
  "Parameters are binders, so the duplicate-binder rule applies; `_` is the
  wildcard exception and may repeat.  Uniquify renames duplicate fn params
  apart, so the discipline is enforced on the raw params."
  [nm params]
  (let [ps (remove #(or (nil? %) (= '_ %)) params)]
    (when (not= (count ps) (count (distinct ps)))
      (fail! "duplicate parameter in `" nm "`: `"
             (first (first (filter #(> (count %) 1) (partition-by identity ps))))
             "` appears twice"))))

(defn- check-case-constants [nm ast]
  ;; Clojure rejects duplicate case test constants at compile time; a book
  ;; is never compiled, so writ owns that contract here
  (walk-ast ast
    (fn [n]
      (when (= :case (:op n))
        (let [seen (atom #{})
              dup (atom nil)]
          (doseq [c (mapcat (fn [t] (case-test-consts nm t))
                            (mapv :test (:clauses n)))]
            (when (and (nil? @dup) (contains? @seen c))
              (reset! dup c))
            (swap! seen conj c))
          (when @dup
            (fail! "duplicate case test constant: `" (pr-str @dup) "` in `"
                   nm "`; a clause for it already exists")))))))

(defn- lookup-shape
  "What a call-position value is: :kw (keyword lookup), :lookup (symbol,
  vector, map or set lookup), :not-fn (never callable on either host) or
  :fn (an ordinary callable)."
  [x]
  (let [v (:val x)]
    (cond
      (and (= :lit (:op x)) (keyword? v)) :kw
      (and (= :lit (:op x))
           (or (symbol? v) (vector? v) (map? v) (set? v))) :lookup
      (and (= :lit (:op x))
           (or (number? v) (string? v) (char? v) (boolean? v) (nil? v))) :not-fn
      (contains? #{:vec :map :set} (:op x)) :lookup
      :else :fn)))

(defn- check-lookup-calls
  "A keyword, symbol, vector, map or set in call position is a lookup
  fn: both hosts reject the call with no arguments, and a lookup takes
  at most the collection and a default (keywords keep the round-13
  minimum -- jolt accepts a keyword call with extra arguments).  A
  number, string, character, boolean or nil is not a function on either
  host at any arity.  A book is never evaluated, so writ owns these
  contracts."
  [nm ast]
  (walk-ast ast
    (fn [n]
      (when (= :invoke (:op n))
        (let [shape (lookup-shape (:fn n))
              argc (count (:args n))]
          (cond
            (= shape :not-fn)
            (fail! "`" (pr-str (:val (:fn n))) "` in `" nm
                   "` is not a function; a number, string, character, "
                   "boolean or nil cannot be called")

            (and (= shape :lookup) (zero? argc))
            (fail! "a collection or symbol is called with no arguments in `" nm
                   "`; the collection to read is missing")

            (and (= shape :lookup) (> argc 2))
            (fail! "a lookup call in `" nm "` takes at most the collection "
                   "and a default but is passed " argc " arguments")

            (and (= shape :kw) (zero? argc))
            (fail! "a keyword is called with no arguments in `" nm
                   "`; the collection to read is missing")))))))

(defn- check-effects
  "Effect code is rejected like throw and interop: an effect fn or macro
  (l/effect-names) in call or value position, unqualified or spelled
  clojure.core/x.  A book name, parameter or local of the same name
  shadows the core one (lower already kept such a head unexpanded)."
  [nm params raw-ast shadow]
  (let [bound (into (conj (set shadow) (qname-of nm))
                    (comp (map qname-of) (remove nil?))
                    (concat params (binder-syms raw-ast)
                            (map :name (named-fns raw-ast))))
        effect! (fn [s]
                  (fail! "`" s "` in `" nm "` is effect code (eval/load, namespace "
                         "or var mutation, state, concurrency or I/O); writ checks "
                         "pure data-and-functions code only"))]
    (walk-ast raw-ast
      (fn [n]
        (when (and (ref? n) (l/host-member? (:name n))
                   (not (contains? l/*assumed-hosts* (l/host-name (:name n)))))
          (fail! "`" (:name n) "` is host interop or effect code; "
                 "writ checks pure data-and-functions code only; if it is pure, "
                 "the spec can assume its signature: (assume " (:name n) " [A -> R])"))
        (when (and (ref? n) (l/effect-head? (:name n) bound))
          (if (contains? l/interop-names (symbol (name (:name n))))
            (fail! "`" (:name n) "` is host interop or effect code; "
                   "writ checks pure data-and-functions code only")
            (effect! (:name n))))))))

(def pair-tails
  "Core fns whose variadic tail is key/value pairs, ported from typedclojure's
  clojure.core annotations, which type the tail as `(t/cat k v) :*`: name
  -> the fixed arguments before the pairs.  Both hosts throw on an odd
  tail."
  '{hash-map 0, array-map 0, sorted-map 0, sorted-map-by 1, assoc 1})

(defn- check-arity! [target ar n*]
  (when (or (< n* (:min ar))
            (and (some? (:max ar)) (> n* (:max ar))))
    (cond
      (nil? (:max ar))
      (fail! "`" target "` takes at least " (:min ar)
             " argument(s) but is passed " n*)
      (= (:min ar) (:max ar))
      (fail! "`" target "` takes " (:max ar)
             " argument(s) but is passed " n*)
      :else
      (fail! "`" target "` takes between " (:min ar) " and "
             (:max ar) " argument(s) but is passed " n*))))

(defn- check-pairs! [nm target n*]
  (when-let [fixed (get pair-tails target)]
    (let [tail (- n* fixed)]
      (when (and (pos? tail) (odd? tail))
        (if (= 'assoc target)
          (fail! "`assoc` in `" nm "` takes an even number of key/vals after "
                 "the map but is passed " tail)
          (fail! "`" target "` in `" nm "` is passed an odd number of map "
                 "entries; keys and values come in pairs"))))))

(defn- type-used! [c nm]
  (fail! "`" c "` in `" nm "` is a type; a type name is not a value or a fn"))

(defn- ctor-built! [c nm]
  (fail! "`" c "` in `" nm "` is a constructor; a constructor appears only in a "
         "`match` pattern -- w/data declares a type for the checker, and a book "
         "takes data apart, it does not build it"))

;; check-names walks a body with a context map cx: :nm, :ok, :shadow and
;; :arities as passed in, :core (clojure.core less the book's names), :pset
;; (params and local binders), :self-ar (the defn's own arity) and
;; :local-fns (named local fns).

(defn- check-core-call!
  "clojure.core/x is the core fn whatever the book binds."
  [{:keys [nm]} n]
  (let [target (qname-of (:name (:fn n)))
        n* (count (:args n))]
    (when-let [ar (get core-arities target)]
      (check-arity! (:name (:fn n)) ar n*))
    (check-pairs! nm target n*)))

(defn- check-var-call! [n]
  (when-not (= 1 (count (:args n)))
    (fail! "Wrong number of args to var, had: "
           (count (:args n))))
  (let [a (first (:args n))]
    (when-not (and (map? a) (= :ref (:op a))
                   (symbol? (:name a)))
      (fail! "The argument to `var` must be a symbol"))))

(defn- check-special-head!
  "Heads that are never book code: set!, a nested definition, a malformed
  var, and the JVM special forms typed.clj.analyzer parses."
  [target n]
  (cond
    (= target 'set!)
    (fail! "`set!` mutates a var; writ checks pure code, "
           "and an affine value cannot be mutated")

    (contains? nested-def-heads (name target))
    (fail! "`" target "` inside a body is not supported: "
           "a book defines names at the top level only, in book order")

    (= target 'var)
    (check-var-call! n)

    (or (contains? '#{throw new monitor-enter monitor-exit
                    reify* deftype* case* import*} target)
        (.startsWith (name target) "."))
    (fail! "`" target "` is host interop or effect code; "
           "writ checks pure data-and-functions code only")))

(defn- check-book-value!
  "w/data declares types for the checker only; a book takes data apart,
  it never builds it, and a type name is not a value or a fn."
  [{:keys [nm arities pset]} target]
  (when (and (not (contains? pset target)) arities
             (:ctor (get arities target)))
    (ctor-built! target nm))
  (when (and (not (contains? pset target)) arities
             (:type (get arities target)))
    (type-used! target nm)))

(defn- call-arity
  "The arity a call to target must match: book fns and ctors first, then
  the defn's own, then the core table for names the book does not bind;
  nil when a local binder or local fn shadows them."
  [{:keys [nm arities shadow pset local-fns self-ar]} target]
  (and (not (contains? pset target))
       (not (contains? local-fns target))
       (or (and arities (get arities target))
           (when (= target (qname-of nm)) self-ar)
           (when-not (and shadow
                          (contains? shadow target))
             (get core-arities target)))))

(defn- check-call-arity!
  "A book is never evaluated, so writ owns the arity contract the host
  would enforce with a runtime ArityException.  A book-bound non-fn name
  is the book's value, never the core one."
  [{:keys [nm ok] :as cx} target n]
  (when-let [ar (call-arity cx target)]
    (if (= ar :not-fn)
      ;; a constant bound by an EARLIER def is not
      ;; callable at any arity; a forward reference stays
      ;; an ordering error, reported by the ok-gate below
      (when (and (some? ok) (contains? ok target))
        (fail! "`" target "` in `" nm "` is not a function; "
               "a constant defined in this book cannot be called"))
      (check-arity! target ar (count (:args n))))))

(defn- core-pairs-target?
  "Whether a call to target reaches the core fn, so its key/value pair
  tail is checked: no param, local, local fn, book name or self binds it."
  [{:keys [nm arities shadow pset local-fns]} target]
  (and (not (contains? pset target))
       (not (contains? local-fns target))
       (not (and arities (get arities target)))
       (not= target (qname-of nm))
       (not (and shadow (contains? shadow target)))))

(defn- unknown-name?
  "Whether target is bound by nothing the defn can see: not a param,
  local, local fn, core fn, earlier book name or the defn itself."
  [{:keys [nm ok core pset local-fns]} target]
  (and (not (contains? pset target))
       (not (contains? local-fns target))
       (not (contains? core target))
       (not (contains? ok target))
       (not= target (qname-of nm))))

(defn- order-fail! [nm target]
  (fail! "`" target "` is used in `" nm
         "` but is defined later or is not a known name; "
         "Bend's defs reference earlier names only, or a name a `(declare " target
         ")` above them introduces"))

(defn- check-unqualified-call!
  "A call whose head is an unqualified name: special heads, book values,
  arity, pair tails, and with `ok` the ordering rule."
  [{:keys [nm ok] :as cx} n]
  (let [target (qname-of (:name (:fn n)))]
    (check-special-head! target n)
    (check-book-value! cx target)
    (check-call-arity! cx target n)
    ;; key/value pair tails of core fns the book does not bind
    (when (core-pairs-target? cx target)
      (check-pairs! nm target (count (:args n))))
    ;; (var x) reads a value, so x itself is checked as a reference
    (when (and (some? ok) (not= target 'var) (unknown-name? cx target))
      (order-fail! nm target))))

(defn- check-invoke-names!
  "The ordering rule governs book-local names only: qualified symbols
  (wc/check-files, w/check) are host API, not book defs.  The host, effect
  and nested-definition gates are not ordering rules, so they run
  standalone too."
  [cx n]
  (when (and (= :ref (:op (:fn n)))
             (= "clojure.core" (namespace (:name (:fn n)))))
    (check-core-call! cx n))
  (when (and (= :ref (:op (:fn n)))
             (nil? (namespace (:name (:fn n)))))
    (check-unqualified-call! cx n)))

(defn- check-ref-names!
  "A value position is a use like a call: a forward def reference must
  not slip through just because it is never invoked."
  [{:keys [nm ok] :as cx} n]
  (let [target (qname-of (:name n))]
    (when (nil? (namespace (:name n)))
      (check-book-value! cx target))
    (when (and (some? ok)
               (nil? (namespace (:name n)))
               ;; var is a special form, not a core fn; (var x) is checked as a call
               (not (contains? '#{nil true false & var} target))
               (unknown-name? cx target))
      (order-fail! nm target))))

(defn- check-names [nm params body-ast ok shadow arities]
  ;; a book is one namespace: a name it binds shadows clojure.core for the
  ;; whole book, so core is disjoined by the book's own names and a forward
  ;; reference reads as the ordering error it is
  (let [cx {:nm nm :ok ok :shadow shadow :arities arities
            :core (if (seq shadow) (reduce disj core-names shadow) core-names)
            :pset (into #{} (comp (map qname-of) (remove nil?))
                        (concat params (binder-syms body-ast)))
            ;; the defn's own signature is a known arity even outside a book
            ;; (w/defn checks through here with arities nil): a self-call must
            ;; match its own parameter vector, not the same-named core fn
            :self-ar (let [ri (first (keep-indexed (fn [i p] (when (= '& p) i)) params))]
                       (if (some? ri)
                         {:min ri :max nil}
                         {:min (count params) :max (count params)}))
            :local-fns (into #{} (map (fn [f] (qname-of (:name f)))) (named-fns body-ast))}]
    (walk-ast body-ast
              (fn [n]
                (case (:op n)
                  :invoke (check-invoke-names! cx n)
                  :ref (check-ref-names! cx n)
                  nil)))))

;; --- law terms -----------------------------------------------------------

(defn- value-refs
  "Names referenced as values (not as call heads) in a raw AST."
  [ast]
  (let [acc (atom #{})]
    (letfn [(walk [a head?]
              (when (map? a)
                (when (and (ref? a) (not head?) (nil? (namespace (:name a))))
                  (swap! acc conj (:name a)))
                (if (= :invoke (:op a))
                  (do (walk (:fn a) true) (doseq [x (:args a)] (walk x false)))
                  (doseq [c (ast-children a)] (walk c false)))))]
      (walk ast false))
    @acc))

(defn check-law-term
  "Check one term of a law like code: calls obey book order and arity,
  effect code is rejected, case constants are distinct and lookups well
  formed.  A name in value position is a variable of the law (implicitly
  universal, or bound by a quantifier), so only call heads must resolve."
  [label form ok shadow arities law-names]
  (let [raw (binding [l/*locals* (into (set shadow) (value-refs (l/lower form)))]
              (l/lower form))
        vars (vec (value-refs raw))]
    (walk-ast raw (fn [n]
                    (when (contains? #{:recur :loop} (:op n))
                      (fail! "a law term in `" label "` cannot loop or recur; state "
                             "the iteration through a defn and cite that"))))
    (doseq [v vars]
      (when (contains? law-names v)
        (fail! "`" v "` in law `" label "` names a law or proof, which is not a value")))
    (check-effects label vars raw shadow)
    (check-case-constants label raw)
    (check-lookup-calls label raw)
    (check-names label vars (l/uniquify raw) ok shadow arities)))

;; --- entry ---------------------------------------------------------------

(defn defn-form?
  [form]
  (and (seq? form) (symbol? (first form)) (contains? #{"defn" "defn-"} (name (first form)))))

(defn- local-fn-arities
  "Local fn name -> arity: named local fns and let/loop binders
  initialized to fns, less any name that is also a fn parameter."
  [raw-ast]
  (let [param-names (atom #{})
        ars (atom {})]
    (walk-ast raw-ast
              (fn [n]
                (cond
                  (= :fn (:op n))
                  (do (doseq [p (remove nil? (:params n))]
                        (swap! param-names conj (qname-of p)))
                      (when (and (:name n) (:writ/arity n))
                        (swap! ars assoc (qname-of (:name n)) (:writ/arity n))))

                  (contains? #{:let :loop} (:op n))
                  (doseq [[b init] (:bindings n)]
                    (when (and (symbol? b) (:writ/arity init))
                      (swap! ars assoc (qname-of b) (:writ/arity init)))))))
    (reduce dissoc @ars @param-names)))

(defn- check-local-arity! [what ar n*]
  (when (or (< n* (:min ar))
            (and (some? (:max ar)) (> n* (:max ar))))
    (if (nil? (:max ar))
      (fail! what " takes at least " (:min ar)
             " argument(s) but is passed " n*)
      (fail! what " takes " (:max ar)
             " argument(s) but is passed " n*))))

(defn- check-local-arities
  "A book is never evaluated, so writ owns the runtime ArityException
  contract for calls to local fns too: named local fns, let/loop binders
  initialized to fns (letfn lowers to those), and anonymous fns called
  directly.  Runs on the raw AST, where binder names and the references
  inside fn bodies agree (uniquify leaves cross-fn references raw).  A
  name that also appears as a fn parameter anywhere shadows with unknown
  arity -- the same flatness trade the book-fn gate makes -- and a local
  fn passed as a value is never arity-checked at its eventual call site."
  [nm raw-ast]
  (let [arities (local-fn-arities raw-ast)]
    (walk-ast raw-ast
      (fn [n]
        (when (= :invoke (:op n))
          (cond
            (and (= :ref (:op (:fn n)))
                 (nil? (namespace (:name (:fn n)))))
            (when-let [ar (get arities (qname-of (:name (:fn n))))]
              (check-local-arity! (str "`" (qname-of (:name (:fn n))) "`") ar (count (:args n))))

            (= :fn (:op (:fn n)))
            (when-let [ar (:writ/arity (:fn n))]
              (check-local-arity! "an anonymous fn" ar (count (:args n))))))))))

(defn- check-defn-name! [nm]
  (when-not (symbol? nm)
    (fail! "First argument to defn must be a symbol, had: `" nm "`"))
  (when (and (symbol? nm) (namespace nm))
    (fail! "Cannot defn namespace qualified symbol: `" nm
           "`; a book is one namespace")))

(defn- check-rest-param! [nm params]
  (source/parse-params params {:simple-rest? true :name nm}))

(defn- check-param-types! [nm params]
  (doseq [i (range (count params))]
    (when (and (= ':- (get params i))
               (or (= i (dec (count params)))
                   (= ':- (get params (inc i)))))
      (fail! "`:-` in `" nm "` must be followed by a type"))))

(defn- check-params!
  "The parameter vector's shape: a single arity, one name after `&`,
  simple symbols, and a type after every `:-`."
  [nm params]
  (when-not (vector? params)
    (fail! (if (and (sequential? params) (seq params)
                    (vector? (first params)))
             (str "`" nm "` is multi-arity; writ checks a single arity")
             (str "`" nm "` requires a vector of parameters"))))
  (check-rest-param! nm params)
  (doseq [p (remove #{'&} params)]
    (when (and (symbol? p) (not (l/valid-binding-symbol? p)))
      (fail! "Bad binding form: `" p "`; a parameter "
             "must be a simple symbol"))))

(defn- defn-parts
  "A defn form's name, attr map, params and body, its shape checked."
  [form]
  (let [[_ nm & tail] form
        _ (check-defn-name! nm)
        tail (if (string? (first tail)) (rest tail) tail)
        attrs (when (map? (first tail)) (first tail))
        tail (if attrs (rest tail) tail)
        params (first tail)
        _ (check-params! nm params)
        body (rest tail)]
    (when (and (= ':- (first body)) (nil? (second body)))
      (fail! "`:-` in `" nm "` must be followed by a return type"))
    (check-param-types! nm params)
    {:nm nm :attrs attrs :params params :body body}))

(defn- check-self-types
  "The defn's own signature types its self-calls."
  [nm params body-ast shadow ctx]
  (let [tenv (or (:tenv ctx) {})
        self {:params (mapv #(ty/binder-type % tenv) (remove #{'&} params))
              :ret (ty/binder-type nm tenv)}]
    (ty/check-types nm params (:tag (meta nm)) body-ast
                    (-> ctx
                        (assoc :tenv tenv :shadow shadow)
                        (update :sigs assoc (qname-of nm) self)))))

(defn check-defn
  "Check one `defn` form.  `ok` is the set of names defined earlier in the
  book (nil skips the ordering rule); `shadow` is every name the book
  binds, which hides clojure.core book-wide.  Returns {:ok true} or throws."
  ([form] (check-defn form nil))
  ([form ok] (check-defn form ok nil))
  ([form ok shadow] (check-defn form ok shadow nil))
  ([form ok shadow arities] (check-defn form ok shadow arities nil))
  ([form ok shadow arities ctx]
   (let [{:keys [nm attrs params body]} (defn-parts form)
         ;; the book's names and the params shadow macros while lowering
         raw-ast (binding [l/*locals* (into (conj (set shadow) nm)
                                            (comp (filter symbol?) (remove #{'&}))
                                            params)]
                   (l/lower (if (= 1 (count body)) (first body) (cons 'do body))))
         body-ast (l/uniquify raw-ast)
         marked? (boolean (or *descend-all* (:writ/descend attrs) (:writ/descend (meta nm))))]
     (check-param-dups nm (vec params))
     (check-recur-shape nm params body-ast)
     (check-effects nm params raw-ast shadow)
     (when *affine*
       (check-quantities nm params raw-ast body-ast)
       (check-overlaps nm params raw-ast)
       (check-captures nm params body-ast shadow))
     (check-case-constants nm raw-ast)
     (check-lookup-calls nm raw-ast)
     (check-local-cycles nm raw-ast)
     (check-termination nm params body-ast
                        (assoc (select-keys ctx [:tenv :const-nats :const-ints :const-defs])
                               :marked? marked? :shadow shadow
                               :measures (:writ/decreases attrs) :requires (:writ/requires attrs)))
     (check-local-arities nm raw-ast)
     (when *affine* (check-fn-reuse nm params body-ast))
     (check-names nm params body-ast ok shadow arities)
     (check-self-types nm params body-ast shadow ctx)
     {:ok true})))
