(ns writ.termination
  "Render deferred recursive termination obligations as ordinary law propositions."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.lower :as l]
            [writ.measure :as measure]))

(defn form [ast]
  (case (:op ast)
    ;; a quoted symbol or list must stay data, not become a name or a call
    :lit (let [v (:val ast)] (if (or (symbol? v) (coll? v)) (list 'quote v) v))
    :ref (:name ast)
    :invoke (apply list (form (:fn ast)) (map form (:args ast)))
    :if (list 'if (form (:test ast)) (form (:then ast)) (form (:else ast)))
    :let (list 'let
               (vec (mapcat (fn [[b init]] [b (form init)]) (:bindings ast)))
               (form (:body ast)))
    :do (apply list 'do (conj (mapv form (:stmts ast)) (form (:ret ast))))
    :case (apply list 'case (form (:scrut ast))
                 (concat (mapcat (fn [{:keys [test body]}] [test (form body)])
                                 (:clauses ast))
                         (when (some? (:default ast)) [(form (:default ast))])))
    :vec (mapv form (:items ast))
    :set (set (map form (:items ast)))
    :map (zipmap (map form (:keys ast)) (map form (:vals ast)))
    (throw (ex-info (str "Writ: unsupported deferred termination AST node " (:op ast)
                         "; use a pure value expression in the measure and recursive arguments")
                    {:writ/error true
                     :termination/unsupported-node (:op ast)
                     :node ast}))))

(defn guard-measures
  "Candidate measures read off the body's `if` tests: for each integer
  comparison, the distance left until it flips -- (< i n) gives (- n i) --
  that distance from each name on the moving side, and each plus one, so
  a step past the bound can still land at zero."
  [body-ast]
  (let [tests (->> body-ast
                   (tree-seq (some-fn map? sequential?) #(if (map? %) (vals %) (seq %)))
                   (filter #(and (map? %) (= :if (:op %))))
                   (map :test))
        gaps (fn [hi lo]
               (cons (list '- hi lo)
                     (for [x (distinct (filter symbol? (tree-seq seq? rest lo)))
                           :when (not= x lo)]
                       (list '- hi x))))]
    (->> (for [t tests
               :when (= :invoke (:op t))
               :let [h (some-> (get-in t [:fn :name]) name symbol)
                     args (try (mapv form (:args t)) (catch Exception _ nil))
                     [a b] args]
               :when args
               d (case [h (count args)]
                   [< 2] (gaps b a)
                   [<= 2] (gaps b a)
                   [> 2] (gaps a b)
                   [>= 2] (gaps a b)
                   ([pos? 1] [zero? 1]) [a]
                   [neg? 1] [(list '- a)]
                   [])
               m [d (list 'inc d)]]
           [m])
         distinct
         (take 16))))

(defn- render [ast]
  (form ast))

(defn- substitute
  "form with bindings replaced by actuals, all at once; locals are the
  names free in form that are not vars (bindings by default)."
  ([form bindings actuals] (substitute form bindings actuals bindings))
  ([form bindings actuals locals]
  (let [form (if (seq? form)
               (render (l/uniquify (binding [l/*locals* (set locals)] (l/lower form))))
               form)
        temps (mapv #(gensym (str "termination-temp-" % "-")) (range (count bindings)))
        form (reduce (fn [f [b tmp]] (l/subst-var f b tmp)) form (map vector bindings temps))]
    (reduce (fn [f [tmp actual]] (l/subst-var f tmp actual)) form (map vector temps actuals)))))

(defn- and-form [forms]
  (cond
    (empty? forms) true
    (= 1 (count forms)) (first forms)
    :else (apply list 'and forms)))

(defn- or-form [forms]
  (if (= 1 (count forms)) (first forms) (apply list 'or forms)))

(defn- foralls [params types body]
  (reduce (fn [p [x t]] (list 'forall [x t] p))
          body
          (reverse (map vector params types))))

(defn- contract-body [contract]
  (nth contract 2))

(defn- hypotheses [{:keys [params path requires]}]
  (let [path-forms (map (fn [[ast positive?]]
                          (let [f (form ast)]
                            (if positive? f (list 'not f))))
                        path)
        old-requires (when requires
                       (substitute (contract-body requires) (second requires) params))]
    (vec (concat path-forms (when old-requires [old-requires])))))

(defn- lex-goal
  "The lexicographic decrease of measures old to new, the decreasing
  component kept nonnegative."
  [old new]
  (or-form (mapv (fn [k]
                   (and-form
                     (concat
                       (map (fn [j] (list '= (nth new j) (nth old j))) (range k))
                       [(list '<= 0 (nth new k))
                        (list '< (nth new k) (nth old k))])))
                 (range (count old)))))

(defn- decrease-goal [{:keys [params args measures]}]
  (let [actuals (mapv form args)
        new (mapv #(substitute % params actuals) measures)]
    {:goal (lex-goal measures new)
     :new-measures new}))

(defn loop-law
  "The proof-required law that a loop-spec's measure decreases at one of
  the loop's `recur`s, the :ordinal'th: for all the fn's params and the
  loop bindings it reads, of the types given, under :requires, the
  invariant and the tests on the way to that recur, each a form (nil
  when absent), the measures, rebound to the recur args, decrease
  lexicographically and stay nonnegative."
  [{:keys [fn params param-types bindings binding-types requires invariant test measures recur-args ordinal]
    :or {ordinal 1}}]
  (let [locals (into (vec params) bindings)
        new (mapv #(substitute % bindings recur-args locals) measures)
        hyps (vec (remove #(or (nil? %) (true? %)) [requires invariant test]))
        goal (lex-goal measures new)
        body (if (seq hyps) (list '=> (and-form hyps) goal) goal)
        free (set (filter symbol? (tree-seq coll? seq (list body))))
        used (filterv free bindings)
        missing (remove #(get binding-types %) used)]
    (when (seq missing)
      (throw (ex-info (str "Writ: `loop-spec " fn "`'s measure is proved as a law over its loop"
                           " bindings, but writ cannot tell that "
                           (str/join ", " (map #(str "`" % "`") missing))
                           " keeps one type round the loop; start it at an integer or at"
                           " one of the fn's parameters, and rebind it to integer arithmetic"
                           " (a list to its `rest`)")
                      {:writ/error true})))
    {:name (symbol (str fn ":loop-decreases:" ordinal))
     :fn fn :kind :loop-decreases :ordinal ordinal
     ;; only the names the law reads: a quantifier over an unread one
     ;; says nothing, and keeps a lemma stated without it from matching
     :prop (let [ps (filterv (comp free first) (map vector params param-types))]
             (foralls (into (mapv first ps) used)
                      (into (mapv second ps) (map binding-types used))
                      body))
     :explain (str "the loop's recur " (pr-str (apply list 'recur recur-args))
                   (when (some? test) (str " when " (pr-str test)))
                   " must decrease " (pr-str measures) " to " (pr-str new))
     :guard-law true
     :termination true
     :opts {:require :proved}}))

(defn law [{:keys [fn kind ordinal params args] :as obligation} sig]
  (if (= :loop-decreases kind)
    (assoc obligation :kind :termination :obligation-kind :loop-decreases)
  (let [actuals (mapv form args)
        call (apply list fn (map form args))
        hyps (hypotheses obligation)
        {:keys [goal new-measures]}
        (case kind
          :decreases (decrease-goal obligation)
          :requires {:goal (substitute (contract-body (:requires obligation))
                                       (second (:requires obligation)) actuals)}
          :nat {:goal (list '<= 0 (nth actuals (:nat-index obligation)))})
        body (if (seq hyps) (list '=> (and-form hyps) goal) goal)
        name (symbol (str fn ":" (name kind) ":" ordinal
                          (when (= :nat kind) (str ":" (:nat-index obligation)))))]
    {:name name
     :fn fn :kind :termination :obligation-kind kind :ordinal ordinal
     :prop (foralls params (:params sig) body)
     :explain (str "recursive call " (pr-str call)
                   (when (= :decreases kind)
                     (str " must decrease " (pr-str (:measures obligation))
                          " to " (pr-str new-measures)))
                   (when (= :requires kind) " must preserve the callee's :requires")
                   (when (= :nat kind) " must keep the Nat argument nonnegative"))
     :guard-law true
     :termination true
     :opts {:require :proved}})))


(defn- resolve-aliases [ast binds]
  (walk/postwalk
    (fn [node]
      (if (and (map? node) (= :ref (:op node)) (contains? binds (:name node)))
        (resolve-aliases (get binds (:name node)) binds)
        node))
    ast))

(defn defer!
  "Collect one recursive decrease and any companions the linear solver cannot
  read.  call holds :measures :params :args :info :path :requires and
  :preserve-nats?, the call site as check.clj sees it."
  [nm call obligations]
  (let [{:keys [measures params args info path requires preserve-nats?]} call
        params (vec (remove #{'&} params))
        binds (:binds info)
        aliases (into (sorted-map)
                      (for [[b init] binds
                            :let [source (get (:sources info) b
                                              (symbol (str/replace (name b) #"__\d+$" "")))]
                            :when (not (contains? (set params) source))]
                        [source (form (resolve-aliases init binds))]))
        ;; a conditional measure, element by element (measure/elements)
        measures (mapv #(substitute % (vec (keys aliases)) (vec (vals aliases))) (measure/elements measures))
        args (mapv #(resolve-aliases % binds) args)
        ;; a test on a loop binding the law cannot quantify is left out:
        ;; it only weakens what the law assumes
        loop-names (set (:loops info))
        loop-ref? (fn [ast] (some #(and (map? %) (= :ref (:op %)) (contains? loop-names (:name %)))
                                  (tree-seq (some-fn map? sequential?) #(if (map? %) (vals %) (seq %)) ast)))
        path (into [] (comp (map (fn [[ast positive?]] [(resolve-aliases ast binds) positive?]))
                            (remove (comp loop-ref? first)))
                   path)
        ordinal (inc (count (filter #(and (= nm (:fn %)) (= :decreases (:kind %)))
                                    @obligations)))
        base {:fn nm :kind :decreases :ordinal ordinal :params params :args args
              :path path :measures measures :requires requires}
        site {:nm nm :params params :args args :info info :path path :requires requires}]
    (swap! obligations conj base)
    (when requires
      (try
        (measure/check-companions! site false :requires)
        (catch clojure.lang.ExceptionInfo e
          (when-not (:measure/unsupported (ex-data e)) (throw e))
          (swap! obligations conj (assoc base :kind :requires)))))
    (when preserve-nats?
      (try
        (measure/check-companions! site true :nat)
        (catch clojure.lang.ExceptionInfo e
          (when-not (:measure/unsupported (ex-data e)) (throw e))
          (doseq [[i p] (map-indexed vector params)
                  :when (= 'Nat (get (:param-types info) p))]
            (swap! obligations conj (assoc base :kind :nat :nat-index i))))))
    nil))
