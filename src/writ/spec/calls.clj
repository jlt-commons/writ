(ns writ.spec.calls
  "The call graph of a namespace, the `calls` and `flow` checks over it,
  and the checks of a `machine`."
  (:require [clojure.string :as str]
            [writ.book :as book]
            [writ.check :as ck]
            [writ.lower :as l]
            [writ.spec.surface :refer [defn-parts source-url]]
            [writ.spec.prop :refer [head?]]
            [writ.spec.static :refer [ns-names]]))

(defn- callee
  "What a name in a body refers to in the call graph: the simple name of
  one of the namespace's own fns, or a qualified fn of another namespace.
  nil for clojure.core, host members, and anything else."
  [s own {:keys [aliases refers]}]
  (cond
    (nil? (namespace s)) (cond (contains? own s) s
                               (contains? refers s) (get refers s))
    (l/host-member? s) nil
    :else (let [q (symbol (namespace s))
                lib (get aliases q q)
                nm (symbol (name s))]
            ;; the namespace decides: other/f is other's f even when this
            ;; namespace has an f of its own
            (cond (and (= lib (:self aliases)) (contains? own nm)) nm
                  (= 'clojure.core lib) nil
                  :else (symbol (name lib) (name s))))))

(defn- body-refs
  "Every name a defn's body refers to, locals excluded.  The body is
  lowered and its binders renamed apart, so a local that shadows a fn is
  not a reference to it.  Code writ cannot lower is read as plain symbols."
  [params body own]
  (try
    (let [ast (binding [l/*locals* own]
                (l/uniquify (l/lower (list* 'fn params body))))]
      (keep #(when (and (map? %) (= :ref (:op %))) (:name %))
            (tree-seq coll? #(if (map? %) (vals %) (seq %)) ast)))
    (catch Throwable _
      (let [locals (set (mapcat l/binding-names params))]
        (remove locals (filter symbol? (tree-seq coll? seq body)))))))

(defn- graph-of
  "{f #{callee}} for each defn and defmacro in `forms`, in the terms of
  `callee`.  A macro calls what it calls as it expands and what its
  expansion names, so an effect shell's receive or with-x macro can be
  held to the layers it must go through."
  [forms]
  (let [nsf (first (filter #(head? % "ns") forms))
        names (assoc-in (ns-names nsf) [:aliases :self] (second nsf))
        defns (keep #(when (or (ck/defn-form? %) (head? % "defmacro")) (defn-parts %)) forms)
        own (set (map :name defns))]
    (into {} (for [{nm :name params :params body :body head :head} defns
                   :let [arities (cond (vector? params) [[params body]]
                                       (seq? params) (for [a (cons params body)
                                                           :when (and (seq? a) (vector? (first a)))]
                                                       [(first a) (rest a)]))]
                   :when (seq arities)]
               ;; a multi-arity fn calls whatever any of its arities calls;
               ;; one arity delegating to another is self-reference, left out
               [nm (disj (into (into #{} (comp (mapcat (fn [[ps b]] (body-refs ps b own)))
                                               (keep #(callee % own names)))
                                     arities)
                               ;; what a macro's expansion names: syntax-quote
                               ;; qualifies it, so it reads as quoted symbols
                               (when (= "defmacro" (name head))
                                 (keep #(when (and (symbol? %) (namespace %)
                                                   (not= "clojure.core" (namespace %)))
                                          (callee % own names))
                                       (tree-seq coll? seq body))))
                         nm)]))))

(defn- home
  "Where a `calls` or `flow` form's fn lives: [its namespace, its simple
  name].  A simple name is the target's."
  [target f]
  (if (namespace f) [(symbol (namespace f)) (symbol (name f))] [target f]))

(defn reach-path
  "The shortest chain of calls from `f` to `g` in `graph`, through the
  namespace's own fns, as [f ... g]; nil when `f` never reaches `g`."
  [graph f g]
  (loop [frontier [[f]], seen #{f}]
    (when (seq frontier)
      (let [nexts (for [path frontier, h (get graph (peek path)) :when (not (contains? seen h))]
                    (conj path h))]
        (or (first (filter #(= g (peek %)) nexts))
            (recur (vec (filter #(contains? graph (peek %)) nexts))
                   (into seen (map peek nexts))))))))

(defn- ns-context
  "The names a namespace's source brings in, and its defns by name."
  [forms]
  (let [nsf (first (filter #(head? % "ns") forms))
        defns (keep #(when (ck/defn-form? %) (defn-parts %)) forms)]
    {:names (assoc-in (ns-names nsf) [:aliases :self] (second nsf))
     :defns (into {} (map (juxt :name identity)) defns)
     :own (set (map :name defns))}))

(defn- dataflow
  "Where each value in a fn comes from.  `ast` is the fn, lowered and
  uniquified.  A source is [:param i], the fn's i-th parameter, or
  [:call g], what a call to g returns.  Returns {:calls [{:g g :args
  [sources ...]}] :result sources}: each call the fn makes to a named fn,
  with the sources of each argument, and the sources of its result.
  A branch's test flows into its value.  A lambda passed to a fn is given
  that call's other arguments, and so is a fn passed by name."
  [ast self own names]
  (let [calls (atom #{})
        un (fn [xs] (reduce into #{} xs))
        named (fn [a] (when (= :ref (:op a)) (callee (:name a) own names)))]
    (letfn [(src [a env sink]
              (case (:op a)
                :ref (or (get env (:name a))
                         (when-let [g (named a)] (when (not= g self) #{[:call g]}))
                         #{})
                :lit #{}
                :if (un [(src (:test a) env sink) (src (:then a) env sink) (src (:else a) env sink)])
                :do (src (:ret a) env sink)
                :let (src (:body a)
                          (reduce (fn [e [b init]]
                                    (let [v (src init e sink)]
                                      (reduce #(assoc %1 %2 v) e (l/binding-names b))))
                                  env (:bindings a))
                          sink)
                :loop (frame (map (comp first) (:bindings a))
                             (mapv #(src (second %) env sink) (:bindings a))
                             (:body a) env)
                :recur (do (swap! sink conj (mapv #(src % env sink) (:args a))) #{})
                :fn (lambda a env #{})
                :case (un (concat [(src (:scrut a) env sink)]
                                  (map #(src (:body %) env sink) (:clauses a))
                                  (when (:default a) [(src (:default a) env sink)])))
                (:vec :set) (un (map #(src % env sink) (:items a)))
                :map (un (map #(src % env sink) (concat (:keys a) (:vals a))))
                :invoke (invoke a env sink)
                #{}))
            ;; a loop, or the fn itself: its binders take their inits and
            ;; whatever each recur passes, until nothing new arrives
            (frame [names inits body env]
              (loop [ins inits, n 0]
                (let [sink (atom [])
                      v (src body (merge env (zipmap names ins)) sink)
                      ins2 (reduce (fn [acc args] (mapv into acc (concat args (repeat #{}))))
                                   ins @sink)]
                  (if (or (= ins2 ins) (< 8 n)) v (recur ins2 (inc n))))))
            (lambda [a env given]
              (let [sink (atom [])]
                (src (:body a) (merge env (zipmap (:params a) (repeat given))) sink)))
            (invoke [a env sink]
              (let [fa (:fn a), args (:args a)
                    g (named fa)
                    plain (remove #(or (= :fn (:op %)) (named %)) args)
                    given (un (map #(src % env sink) plain))
                    arg-src (fn [x] (cond (= :fn (:op x)) (lambda x env given)
                                          :else (src x env sink)))]
                (cond
                  (= :fn (:op fa))
                  (let [s (atom [])]
                    (src (:body fa) (merge env (zipmap (:params fa) (map #(src % env sink) args))) s))

                  (= g self)
                  (do (swap! sink conj (mapv #(src % env sink) args))
                      (un (map #(src % env sink) args)))

                  :else
                  (let [srcs (mapv arg-src args)]
                    ;; a fn passed by name is called on the other arguments
                    (doseq [x args :let [h (named x)] :when (and h (not= h self))]
                      (swap! calls conj {:g h :args [given]}))
                    (when g (swap! calls conj {:g g :args srcs}))
                    (un (concat srcs [(src fa env sink)]
                                (when g [#{[:call g]}])))))))]
      (let [ps (:params ast)
            v (frame ps (mapv (fn [i] #{[:param i]}) (range (count ps))) (:body ast) {})]
        {:calls (vec @calls) :result v}))))

(defn- flow-facts*
  [ctx f]
  (when-let [{params :params body :body} (get (:defns ctx) f)]
    (let [ast (binding [l/*locals* (:own ctx)]
                (l/uniquify (l/lower (list* 'fn params body))))]
      (assoc (dataflow ast f (:own ctx) (:names ctx)) :arity (count params)))))

(defn flow-facts
  "How data moves through fn `f` of namespace `ns-sym`, read from source:
  {:calls [{:g g :args [sources ...]}] :result sources :arity n}.  A
  source is [:param i] or [:call g].  Nothing is checked."
  [ns-sym f]
  (flow-facts* (ns-context (book/read-forms (source-url ns-sym))) f))

(defn- flow-link-error
  "What is wrong with link a -> b of a flow chain of fn f, by its facts,
  where pos gives each parameter's position; nil when nothing is."
  [f facts pos a b]
  (let [t (if (contains? pos a) [:param (pos a)] [:call a])
        from (str "`" a "`")]
    (cond
      (= :result b)
      (when-not (contains? (:result facts) t)
        (str "what `" f "` returns does not come from " from))

      (not-any? #(= b (:g %)) (:calls facts))
      (str "`" f "` never calls `" b "`")

      (not-any? #(and (= b (:g %)) (some (fn [x] (contains? x t)) (:args %)))
                (:calls facts))
      (str "`" b "` is never given anything that comes from " from))))

(defn- flow-shape-errors
  "The names in a flow of f that are neither its parameters ps nor fns of
  target, and a parameter count f does not take."
  [f target ps facts unknown]
  (concat
    (for [l unknown]
      (str "the flow of `" f "` names `" l "`, which is neither a parameter of `" f
           "` nor a fn of " target))
    (when (not= (count ps) (:arity facts))
      [(str "the flow of `" f "` names " (count ps) " parameter(s), but `" f "` takes "
            (:arity facts))])))

(defn- flow-form-errors
  "What is wrong with a `flow` of fn f, whose facts were read from
  target's source: an fn it cannot find or read, names it does not know,
  or a link of a chain the data does not follow."
  [{:keys [f target ps chains facts unknown]}]
  (cond
    (nil? facts)
    [(str "the spec gives `" f "` a flow, but " target " defines no fn `" f "`")]

    (:unreadable facts)
    [(str "writ cannot follow the data through `" f "`: " (:unreadable facts))]

    (or (seq unknown) (not= (count ps) (:arity facts)))
    (flow-shape-errors f target ps facts unknown)

    :else
    (let [pos (zipmap ps (range))]
      (distinct
        (for [c chains, [a b] (partition 2 1 c)
              err [(flow-link-error f facts pos a b)]
              :when err]
          err)))))

(defn check-flows
  "Each `flow` form against the source of the namespace its fn is in."
  [{:keys [target flows]} forms forms-of]
  (vec (for [[qf ps chains] flows]
           (let [[hns f] (home target qf)
                 ctx (ns-context (if (= hns target) forms (forms-of hns)))
                 facts (try (flow-facts* ctx f)
                            (catch Throwable ex {:unreadable (or (ex-message ex) (str ex))}))
                 pos (zipmap ps (range))
                 show #(if (= :result %) "result" (str %))
                 unknown (distinct (for [c chains, l c
                                         :when (and (symbol? l) (not (contains? pos l))
                                                    (nil? (namespace l)) (not (contains? (:own ctx) l)))]
                                     l))
                 errors (flow-form-errors {:f f :target hns :ps ps :chains chains
                                           :facts facts :unknown unknown})]
             (cond-> {:fn qf :chains (mapv #(str/join " -> " (map show %)) chains)
                      :status (if (seq errors) :failed :ok)}
               (seq errors) (assoc :errors (vec errors)))))))

(defn call-graph
  "The call graph of a namespace, read from its source: {f #{g ...}} for
  each of its defns and macros.  The namespace is loaded only so that
  ::alias/k keywords read as they compile; nothing of it is run.  A callee is one of its own fns
  by simple name, or a fn of another namespace, qualified in full.
  clojure.core, host members and self-recursion are left out.  Effect
  code is read too; nothing here is checked."
  [ns-sym]
  (graph-of (book/read-forms (source-url ns-sym))))

(defn reachable-fns
  "nm and the fns of ns-sym its code reaches, by simple name."
  [ns-sym nm]
  (let [g (try (call-graph ns-sym) (catch Throwable _ {}))]
    (loop [todo [nm] seen #{}]
      (if-let [x (first todo)]
        (if (contains? seen x)
          (recur (rest todo) seen)
          (recur (concat (rest todo) (filter #(nil? (namespace %)) (get g x))) (conj seen x)))
        seen))))

(defn- qualified-graph
  "Call graph `local` of namespace n, every fn by its qualified name."
  [n local]
  (let [q (fn [x] (if (namespace x) x (symbol (str n) (str x))))]
    (into {} (for [[f cs] local] [(q f) (set (map q cs))]))))

(defn- called-libs
  "The namespaces call graph `local` calls into that are not in seen,
  leaving out clojure.* and jolt.*."
  [local seen]
  (distinct (for [cs (vals local), c cs
                  :let [lib (some-> (namespace c) symbol)]
                  :when (and lib (not (re-find #"^(clojure|jolt)\." (str lib)))
                             (not (contains? seen lib)))]
              lib)))

(defn- lib-forms
  "[lib forms] for each of libs whose source forms-of can read."
  [forms-of libs]
  (keep (fn [lib] (when-let [fs (try (forms-of lib) (catch Throwable _ nil))] [lib fs])) libs))

(defn wide-graph
  "The call graph across the project namespaces reachable from ns-sym,
  every fn by its qualified name, so a reach can go from a shell through
  the core it calls into the helpers that core calls.  clojure.* and
  jolt.* are left out, as is a namespace whose source cannot be read."
  [ns-sym forms forms-of]
  (loop [todo [[ns-sym forms]], seen #{}, g {}]
    (if-let [[n fs] (first todo)]
      (if (contains? seen n)
        (recur (rest todo) seen g)
        (let [local (graph-of fs)
              more (lib-forms forms-of (called-libs local seen))]
          (recur (concat (rest todo) more) (conj seen n) (into g (qualified-graph n local)))))
      g)))

(defn- calls-reach-result
  "A `calls` form of reach, {:through [...] :not [...]}, against the
  graph across namespaces wide: every :through reached from qf's fn f
  in namespace hns, and no :not."
  [qf gs hns f wide]
  (let [q (fn [x] (if (namespace x) x (symbol (str hns) (str x))))
        ;; a path names the shell's own fns simply, as the spec does
        plain (fn [x] (if (= (namespace x) (str hns)) (symbol (name x)) x))
        reach (fn [g] (some->> (reach-path wide (q f) (q g)) (mapv plain)))
        missing (vec (remove reach (:through gs)))
        reached (vec (keep reach (:not gs)))]
    (if (and (empty? missing) (empty? reached))
      {:fn qf :calls gs :status :ok}
      {:fn qf :calls gs :status :failed :unreached missing :reached reached})))

(defn- calls-set-result
  "A `calls` form of a set against what fn qf calls: no more, no less."
  [qf gs actual]
  (let [declared (set gs)
        missing (vec (sort-by str (remove actual declared)))
        extra (vec (sort-by str (remove declared actual)))]
    (if (and (empty? missing) (empty? extra))
      {:fn qf :calls gs :status :ok}
      {:fn qf :calls gs :status :failed :missing missing :extra extra})))

(defn check-calls
  "Each `calls` form against the call graph of the namespace its fn is in:
  the target's, read from `forms`, or another's, read by `forms-of`."
  [{:keys [target calls]} forms forms-of]
  (vec (for [[qf gs] (sort-by (comp str first) calls)]
         (let [[hns f] (home target qf)
               ;; a fn of f's own namespace, however it is written, is the
               ;; graph's simple name
               own (fn [g] (if (= (namespace g) (str hns)) (symbol (name g)) g))
               gs (if (map? gs) (update-vals gs #(mapv own %)) (mapv own gs))
               graph (graph-of (if (= hns target) forms (forms-of hns)))
               actual (get graph f)
               names (if (map? gs) (apply concat (vals gs)) gs)
               unknown (first (filter #(and (nil? (namespace %)) (not (contains? graph %))) names))]
           (cond
             (nil? actual)
             {:fn qf :calls gs :status :failed
              :error (str "the spec gives `" qf "` a call set, but " hns " defines no fn `" f "`")}

             unknown
             {:fn qf :calls gs :status :failed
              :error (str "the spec says `" qf "` calls `" unknown "`, but " hns
                          " defines no fn `" unknown "`")}

             (map? gs)
             ;; reach is read across namespaces: a shell reaches a helper
             ;; through the core it calls
             (calls-reach-result qf gs hns f
                                 (wide-graph hns (if (= hns target) forms (forms-of hns)) forms-of))

             :else
             (calls-set-result qf gs actual))))))

;; --- machines ----------------------------------------------------------------------

(defn- enum-values
  "Every value of type `t`, when it has only field-less constructors (or
  is Bool), in declaration order; nil otherwise."
  [t data]
  (cond
    (= 'Bool t) [true false]
    (symbol? t)
    (when-let [f (first (filter #(= t (second %)) data))]
      (let [ctors (remove vector? (drop 2 f))]
        (when (every? symbol? ctors)
          (mapv (fn [c] [(keyword (name c))]) ctors))))
    :else nil))

(defn table-edges
  "[from event to] for each transition the table lists."
  [transitions]
  (for [[s evs] transitions, [ev t] evs] [s ev t]))

(defn find-path
  "The shortest path of edges from `from` to `to`, never passing through
  `avoid`, as [[s ev t] ...]; nil when there is none.  A path has at least
  one edge."
  [edges from to avoid]
  (loop [frontier (mapv (fn [e] [e]) (filter #(= from (first %)) edges))
         seen #{from}]
    (when (seq frontier)
      (let [done (first (filter #(= to (nth (peek %) 2)) frontier))]
        (or done
            (let [nexts (for [path frontier
                              :let [t (nth (peek path) 2)]
                              :when (and (not (contains? seen t)) (not= t avoid))
                              e edges :when (= t (first e))]
                          (conj path e))]
              (recur (vec nexts) (into seen (map #(nth (peek %) 2) frontier)))))))))

(defn reachable [edges from]
  (loop [todo (conj clojure.lang.PersistentQueue/EMPTY from), seen #{from}]
    (if-let [s (peek todo)]
      (let [ts (remove seen (map #(nth % 2) (filter #(= s (first %)) edges)))]
        (recur (into (pop todo) ts) (into seen ts)))
      seen)))

(defn- find-cycle
  "The first loop a depth-first walk from `from` runs into, as the path
  around it, [a b a]; nil when every walk ends."
  [edges from]
  (let [succ (reduce (fn [m [a _ b]] (update m a (fnil conj []) b)) {} edges)]
    (letfn [(walk [s path on done]
              (reduce (fn [done t]
                        (cond
                          (:cycle done) done
                          (contains? on t) {:cycle (conj (subvec path (first (keep-indexed #(when (= t %2) %1) path))) t)}
                          (contains? done t) done
                          :else (walk t (conj path t) (conj on t) done)))
                      (conj done s)
                      (get succ s)))]
      (:cycle (walk from [from] #{from} #{})))))

(defn no-final-error
  "From s no final state can be reached, with the loop that keeps it
  there when there is one."
  [edges s]
  (str "from " (pr-str s) " no final state can be reached"
       (when-let [c (find-cycle edges s)]
         (str ": it loops " (str/join " -> " (map pr-str c))))))

(defn show-path [path]
  (apply str (pr-str (first (first path)))
         (for [[_ ev t] path] (str " -" (pr-str ev) "-> " (pr-str t)))))

(defn- machine-domain
  "[states events] a machine's step is checked over."
  [[_ {:keys [step start transitions final states events]}] {:keys [anns data]}]
  (let [sig (get anns step)
        listed (distinct (concat [start] (keys transitions)
                                 (mapcat vals (vals transitions)) final))]
    [(vec (or states (enum-values (first (:params sig)) data) listed))
     (vec (or events (enum-values (second (:params sig)) data)
              (distinct (mapcat keys (vals transitions)))))]))

(defn machine-prop
  "The machine's table as one closed proposition, so the adequacy check
  holds each stand-in for the step fn to it as it does to the laws."
  [[_ {:keys [step transitions]} :as m] e]
  (let [[states events] (machine-domain m e)]
    (cons 'and (for [s states, ev events]
                 (list '= (list step (list 'quote s) (list 'quote ev))
                       (list 'quote (get-in transitions [s ev] s)))))))

(defn- machine-mismatches
  "Each state and event where step fn f disagrees with the table: what
  the table wants, what f gives, and whether the table lists it."
  [f transitions states events]
  (vec (for [s states, ev events
             :let [listed? (contains? (get transitions s) ev)
                   want (get-in transitions [s ev] s)
                   got (try (f s ev) (catch Throwable t {:threw (ex-message t)}))]
             :when (not= want got)]
         (cond-> {:state s :event ev :expected want :actual got}
           (not listed?) (assoc :unlisted true)))))

(defn- machine-rule-errors
  "The table against the machine's own constraints: every state reached
  from the start, a final state from each, :never and :before."
  [{:keys [start transitions final never before]} states]
  (let [edges (table-edges transitions)
        from-start (reachable edges start)]
    (vec (concat
           (for [s states :when (not (contains? from-start s))]
             (str (pr-str s) " cannot be reached from the start " (pr-str start)))
           (when (seq final)
             (for [s states
                   :when (and (contains? from-start s)
                              (not-any? (reachable edges s) final))]
               (no-final-error edges s)))
           (for [[a b] never
                 :let [p (find-path edges a b nil)]
                 :when p]
             (str (pr-str a) " must never lead to " (pr-str b) ", but it does: "
                  (show-path p)))
           (for [[a b] before
                 :let [p (when (not= start a) (find-path edges start b a))]
                 :when p]
             (str (pr-str b) " must be reached only through " (pr-str a) ", but "
                  (show-path p) " avoids it"))))))

(defn- show-mismatch
  "A mismatch of step fn `step` with the table, to read."
  [step {:keys [state event expected actual unlisted]}]
  (str "(" step " " (pr-str state) " " (pr-str event) ") is "
       (if (and (map? actual) (:threw actual))
         (str "a throw: " (:threw actual))
         (pr-str actual))
       ", but the table says " (pr-str expected)
       (when unlisted " (no transition listed: the state stays)")))

(defn check-machine
  "Run the target's step fn over every state and event, against the table,
  then check the table against the machine's own constraints."
  [[nm {:keys [step transitions] :as spec} :as m] e target]
  (let [f (some-> (ns-resolve (the-ns target) step) deref)
        [states events] (machine-domain m e)
        mismatches (machine-mismatches f transitions states events)
        errors (machine-rule-errors spec states)
        base {:machine nm :step step :states (count states) :events (count events)}]
    (if (and (empty? mismatches) (empty? errors))
      (assoc base :status :ok)
      (assoc base :status :failed
                  :mismatches (mapv #(dissoc % :unlisted) mismatches)
                  :shown (mapv #(show-mismatch step %) mismatches)
                  :errors errors))))
