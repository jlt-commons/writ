(ns writ.spec.laws
  "Evaluating laws: a closed law run once, a universal one tested against
  generated inputs, an existential's witness searched for."
  (:require [clojure.string :as str]
            [writ.lower :as l]
            [writ.prove.term :as pterm]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [writ.spec.check-scope :as scope]
            [writ.spec.prop :refer [head? plain quant? refinement]]
            [writ.spec.gen :as wgen :refer [type->gen]]
            [writ.spec.state-search :as ss]
            [writ.spec.surface :refer [registry]]
            [writ.spec.vars :as sv]))

;; --- evaluating laws ---------------------------------------------------------

(defn- private-names
  "The names of target's private vars, or #{} when it is not loaded."
  [target]
  (try (set (for [[k v] (ns-interns (the-ns target)) :when (:private (meta v))] k))
       (catch Throwable _ #{})))

(defn- qualify*
  "qualify, with :privates, the target's private names the spec ns does
  not itself resolve, and :aliases, alias -> namespace name, given or
  read (lazily) off the loaded namespaces."
  [form {:keys [bound publics interns target spec-ns own privates aliases]}]
  (let [privates (delay (or privates
                            (set (filter #(nil? (try (ns-resolve (the-ns spec-ns) %) (catch Throwable _ nil)))
                                         (private-names target)))))
        aliases (delay (or aliases
                           (try (into {} (for [[a n] (ns-aliases (the-ns spec-ns))] [a (ns-name n)]))
                                (catch Throwable _ {}))))]
    (l/transform-free
     form bound
     (fn [f]
       (cond
         (nil? (namespace f))
         (cond (contains? own f) (get own f)
               (contains? publics f) (symbol (name target) (name f))
               (contains? interns f) (symbol (name spec-ns) (name f))
               (contains? @privates f) (symbol (name target) (name f))
               :else f)
         ;; an alias of the spec's, set/intersection, by its namespace's
         ;; own name, which the prover knows
         :else
         (if-let [a (get @aliases (symbol (namespace f)))]
           (symbol (str a) (name f))
           f))))))

(defn qualify
  "Resolve a law's free names the way the spec reads them: a target public
  first, then a name the spec ns interns, then a private var of the target
  that the spec ns does not itself name; bound names and anything else
  (core, aliases) are left for eval in the spec ns.  own, name ->
  qualified name, comes before all three: a lemma reads the defns of its
  proof namespace first.  A private name evaluates through eval-in."
  ([form bound target-publics spec-interns target spec-ns]
   (qualify form bound target-publics spec-interns target spec-ns {}))
  ([form bound target-publics spec-interns target spec-ns own]
   (qualify* form {:bound bound :publics target-publics :interns spec-interns
                   :target target :spec-ns spec-ns :own own})))

(defn- private-var?
  "Does qualified symbol s name a private var?"
  [s]
  (boolean (and (symbol? s) (namespace s)
                (some-> (try (find-var s) (catch Throwable _ nil)) meta :private))))

(defn open-private
  "form with each qualified name of a private var read through the var,
  @#'ns/f, so a law evaluated outside the target's namespace reaches the
  fns and values the code keeps private.  Only the evaluated form changes:
  the law, and what the prover reads, still say (f x)."
  [form]
  (cond
    (private-var? form) (list 'deref (list 'var form))
    (and (seq? form) (contains? '#{quote var} (first form))) form
    (seq? form) (with-meta (apply list (map open-private form)) (meta form))
    (map-entry? form) form
    (record? form) form
    (map? form) (into (empty form) (map (fn [[k v]] [(open-private k) (open-private v)])) form)
    (coll? form) (into (empty form) (map open-private) form)
    :else form))

(defn eval-in
  "form evaluated in namespace ns, a private var of another namespace
  read through its var (open-private)."
  [ns form]
  (binding [*ns* (the-ns ns)] (eval (open-private form))))

(defn proof-own
  "name -> qualified name for the defns a proof namespace interns."
  [proof-ns]
  (if proof-ns
    (into {} (for [[k v] (ns-interns (the-ns proof-ns)) :when (fn? @v)]
               [k (symbol (name proof-ns) (name k))]))
    {}))

(defn calls-target?
  "Does a qualified law mention any fn of the target namespace?"
  [qp target]
  (boolean (some #(and (symbol? %) (= (name target) (namespace %)))
                 (tree-seq coll? seq qp))))

(def ^:dynamic *in-code*
  "Is the target's code, or a law, running?  An assumed fn's signature
  types those calls; writ's own calls to the fn, and the fn's calls to
  itself, are not the spec's to type."
  false)

(defn evaluator
  "Compile and cache term fns: (ev vars term env) runs `term` with the
  variables bound from env."
  [spec-ns]
  ;; keyed by the printed term: '(a b) and '[a b] are =, but not the same term
  (let [cache (atom {})
        ;; a behaviour spec's vars: each term runs with them put back after it
        state (sv/refs-of (get @registry spec-ns))]
    (fn [vars term env]
      (let [k (pr-str [vars term])
            f (or (get @cache k)
                  (let [f (eval-in spec-ns (list 'fn (vec vars) term))]
                    (swap! cache assoc k f)
                    f))]
        ;; compiling the term is writ's; running it is the law's
        (binding [*in-code* true]
          (sv/isolated state #(apply f (map (fn [x] (get env x)) vars))))))))

(defn- run-term
  "{:ok v} or {:thrown msg}."
  [ctx term env]
  (try {:ok ((:ev ctx) (:vars ctx) term env)}
       (catch Throwable e {:thrown (or (ex-message e) (str e))})))

(defn- literal? [x]
  (or (number? x) (string? x) (keyword? x) (char? x) (boolean? x) (nil? x)
      (and (coll? x) (empty? x))))

(declare holds)

(defn- sample-quant
  "A nested quantifier: sampled over a handful of generated values."
  [ctx [q [x t] body] env]
  (let [ctx* (update ctx :vars conj x)
        g (type->gen t (:tenv ctx))
        ;; drawn from the values around it, so a check with a seed
        ;; replays the same samples
        base (hash env)
        vals (map #(gen/generate g % (+ base %)) (range 20))
        rs (map #(holds ctx* body (assoc env x %)) vals)]
    (if (= "forall" (name q))
      (or (first (filter #(= :fail (:result %)) rs)) {:result :pass})
      (or (first (filter #(= :pass (:result %)) rs))
          {:result :fail :detail [[(list q [x t] '...) "no witness among 20 samples"]]}))))

(defn- binding-form?
  "A form whose arguments are not all expressions: a special form or a
  macro, such as `let`, whose binding vector cannot be evaluated alone.
  The connectives are kept, since each of their arguments is one."
  [p]
  (let [h (first p)]
    (and (symbol? h)
         (not (contains? '#{or and when if not} (symbol (name h))))
         (or (special-symbol? h)
             (boolean (some-> (ns-resolve (the-ns 'clojure.core) h) meta :macro))))))

(defn- holds-equal
  "An equality (= a b) under env: both sides run, and the same value."
  [ctx p env]
  (let [[_ a b] p
        ra (run-term ctx a env)
        rb (run-term ctx b env)
        show (fn [r] (if (contains? r :ok) (pr-str (:ok r)) (str "threw: " (:thrown r))))]
    (if (and (contains? ra :ok) (contains? rb :ok) (= (:ok ra) (:ok rb)))
      {:result :pass}
      {:result :fail
       :detail (cond-> [[a (show ra)] [b (show rb)]]
                 ;; they print alike: a NaN inside, which = says is not itself
                 (and (contains? ra :ok) (contains? rb :ok) (pterm/same (:ok ra) (:ok rb)))
                 (conj [(list '= a b) "false only because = says NaN is not NaN; compare with same, where a NaN is the same as a NaN"]))})))

(defn- term-arg-values
  "Each argument of a failing term p shown with its value under env, but
  the literals, the names and the fn literals, whose values print as
  objects."
  [ctx p env]
  (when (and (seq? p) (not (binding-form? p)))
    (keep (fn [a]
            (when-not (or (literal? a) (symbol? a)
                          (and (seq? a) (contains? '#{fn fn*} (first a))))
              (let [ra (run-term ctx a env)]
                [a (if (contains? ra :ok) (pr-str (:ok ra))
                       (str "threw: " (:thrown ra)))])))
          (rest p))))

(defn- holds-term
  "A term p taken as a proposition under env: true when it runs to a
  truthy value."
  [ctx p env]
  (let [r (run-term ctx p env)]
    (cond
      (:thrown r) {:result :fail :detail [[p (str "threw: " (:thrown r))]]}
      (:ok r) {:result :pass}
      :else
      {:result :fail
       :detail (into [[p (pr-str (:ok r))]]
                     (term-arg-values ctx p env))})))

(defn holds
  "Evaluate proposition `p` under env: {:result :pass|:fail|:discard
  :detail [[term value-or-note]]}."
  [ctx p env]
  (cond
    (head? p "=") (holds-equal ctx p env)

    (head? p "and")
    (or (first (remove #(= :pass (:result %)) (map #(holds ctx % env) (rest p))))
        {:result :pass})

    (head? p "=>")
    (let [h (holds ctx (nth p 1) env)]
      (if (= :pass (:result h))
        (holds ctx (nth p 2) env)
        {:result :discard}))

    (quant? p) (sample-quant ctx p env)

    :else (holds-term ctx p env)))

(defn leading-foralls [p]
  (loop [p p, bs []]
    (if (head? p "forall")
      (let [[_ [x t] body] p] (recur body (conj bs [x t])))
      [bs p])))

(defn- leading-exists [p]
  (loop [p p, bs []]
    (if (head? p "exists")
      (let [[_ [x t] body] p] (recur body (conj bs [x t])))
      [bs p])))

(def ^:private witness-trials 1000)

(defn- comparison-form?
  "Is f an order comparison, (< a b) and its kin?"
  [f]
  (and (seq? f) (contains? '#{< <= > >=} (first f))))

(defn- let-head?
  "Is f a let with its binding vector?"
  [f]
  (and (seq? f) (contains? '#{let clojure.core/let} (first f)) (vector? (second f))))

(defn- let-bound-names
  "The names a let's binding left-hand sides bind."
  [lhs]
  (set (filter #(and (symbol? %) (not= '& %)) (tree-seq coll? seq lhs))))

(defn- under-lets
  "f inside each binding vector of lets that binds a name it reads: a
  comparison that reads a name a let around it binds is taken with that
  let, so a test runs it where the name has its value."
  [lets f]
  (reduce (fn [f bv]
            (if (some (let-bound-names (take-nth 2 bv)) (tree-seq coll? seq f))
              (list 'let bv f)
              f))
          f (reverse lets)))

(defn- atom-walk
  "Each comparison inside f, under the lets around it, but not inside a
  fn literal, whose locals a test cannot bind."
  [f lets]
  (cond
    (and (seq? f) (contains? '#{fn fn* letfn} (first f))) []
    (let-head? f) (let [bv (second f)]
                    (concat (mapcat #(atom-walk % lets) (take-nth 2 (rest bv)))
                            (mapcat #(atom-walk % (conj lets bv)) (drop 2 f))))
    (seq? f) (concat (when (comparison-form? f) [(under-lets lets f)]) (mapcat #(atom-walk % lets) (rest f)))
    (coll? f) (mapcat #(atom-walk % lets) f)
    :else []))

(defn- asserted-atoms
  "The atoms of a law's conclusion f, without the comparisons it asserts,
  alone or as a part of an `and`."
  [f lets]
  (cond (head? f "and") (mapcat #(asserted-atoms % lets) (rest f))
        ;; (if test then true), a composed law's guard: then is what it asserts
        (and (head? f "if") (= 4 (count f)) (true? (nth f 3)))
        (concat (atom-walk (nth f 1) lets) (asserted-atoms (nth f 2) lets))
        (let-head? f) (let [bv (second f)]
                        (concat (mapcat #(atom-walk % lets) (take-nth 2 (rest bv)))
                                (mapcat #(asserted-atoms % (conj lets bv)) (drop 2 f))))
        (comparison-form? f) (mapcat #(atom-walk % lets) (rest f))
        ;; each way an `or` can hold is a case of the law: one
        ;; never true is a case no test reached, such as a tie
        (head? f "or") (concat (map #(under-lets lets %) (rest f)) (mapcat #(atom-walk % lets) (rest f)))
        :else (atom-walk f lets)))

(defn- connective-parts
  "The parts of f under its and, or and not, flattened."
  [f]
  (if (and (seq? f) (contains? '#{and or not} (first f))) (mapcat connective-parts (rest f)) [f]))

(declare law-atom-parts*)

(defn- law-atom-parts
  "The clauses of a law whose outcome a test should see both ways: each
  comparison in it, and each part of its hypotheses, that mentions one of
  its variables.  Not inside a fn literal, whose locals a test cannot
  bind, and not a comparison the conclusion asserts, alone or as a part
  of an `and`: that one is false only where the law fails, so seeing it
  one way is the law holding.  At most 8."
  [body vars]
  (if (head? body "with-vars")
    ;; a law over a behaviour spec's vars: its clauses, each run with the vars set as the law sets them
    (let [[h bv & forms] body
          {:keys [atoms hyp-atoms]} (law-atom-parts (last forms) vars)
          wrap #(list h bv %)]
      {:atoms (mapv wrap atoms) :hyp-atoms (set (map wrap hyp-atoms))})
    (law-atom-parts* body vars)))

(defn- law-atom-parts*
  [body vars]
  (let [vars (set vars)
        mentions? (fn [f] (some vars (tree-seq coll? seq f)))
        [hyps concl] (loop [p body, hs []]
                       (if (head? p "=>") (recur (nth p 2) (conj hs (nth p 1))) [hs p]))
        keep* #(filter (fn [f] (and (seq? f) (mentions? f))) %)
        hs (keep* (concat (mapcat connective-parts hyps) (mapcat #(atom-walk % []) hyps)))
        all (vec (take 8 (distinct (concat hs (keep* (asserted-atoms concl []))))))]
    {:atoms all :hyp-atoms (set hs)}))

(defn law-atoms [body vars] (:atoms (law-atom-parts body vars)))

(defn- count-atoms!
  "Note how each atom came out at env, in counts: {atom {true n false n}}."
  [ctx atoms counts env]
  (doseq [a atoms]
    (let [r (run-term ctx a env)]
      (when (contains? r :ok)
        (swap! counts update-in [a (boolean (:ok r))] (fnil inc 0))))))

(defn- scalars-inside
  "The scalars inside v, map keys too, each with the key it sits under
  (nil for a map key or an element): [[key x] ...]."
  [v]
  (letfn [(walk [k v]
            (cond
              (map? v) (mapcat (fn [[mk x]] (concat (walk nil mk) (walk mk x))) v)
              (coll? v) (mapcat #(walk nil %) v)
              (or (integer? v) (keyword? v)) [[k v]]
              :else []))]
    (vec (walk nil v))))

(defn- records-inside
  "The maps inside v, at any depth, that hold a scalar under a keyword:
  the records a law's scalars may be about."
  [v]
  (letfn [(walk [v]
            (cond
              (map? v) (concat (when (some (fn [[k x]] (and (keyword? k) (or (integer? x) (keyword? x)))) v) [v])
                               (mapcat walk (vals v)))
              (coll? v) (mapcat walk v)
              :else []))]
    (vec (walk v))))

(defn- focus-points
  "Each scalar inside v, with the map keys on the way to it and the
  record it sits in: {:vals [key ... value] :rec map}.  A law's scalars
  asked about one such point -- a line and a member of it, a lot's sku
  and a time near its expiry -- meet the case the law is about."
  [v]
  (letfn [(walk [v keys rec]
            (cond
              (map? v) (let [rec (if (some (fn [[k x]] (and (keyword? k) (or (integer? x) (keyword? x)))) v) v rec)]
                         (mapcat (fn [[k x]] (walk x (if (or (integer? k) (keyword? k)) (conj keys k) keys) rec)) v))
              (coll? v) (mapcat #(walk % keys rec) v)
              (or (integer? v) (keyword? v)) [{:vals (conj keys v) :rec rec}]
              :else []))]
    (vec (walk v [] nil))))

(defn- scalar-kind
  "The kind of scalar a law's variable of type t is, for related-gen:
  :nat, :int or :kw, or nil for any other type."
  [t tenv]
  (let [t (plain t)]
    (when (and (symbol? t) (not (refinement t tenv)))
      ({'Nat :nat 'Int :int 'Keyword :kw} t))))

(defn- fits-kind?
  "Is x a value of scalar kind?"
  [kind x]
  (case kind
    :nat (and (integer? x) (<= 0 x))
    :int (integer? x)
    :kw (keyword? x)))

(defn- twinned-records
  "The records of recs alike but for one field to another of them."
  [recs]
  (filterv (fn [r] (some (fn [o] (and (not (identical? r o)) (= (set (keys r)) (set (keys o)))
                                      (>= 1 (count (filter #(not= (get r %) (get o %)) (keys r))))))
                         recs))
           recs))

(defn- trial-focus
  "What one related trial is about, from the law's values vs and their
  kinds: the scalars inside its structured values, the point it asks
  after, the record, and by-place, each scalar's position to the
  point's key or value when the trial places them in order."
  [vs kinds ri]
  (let [structured (mapcat (fn [v kind] (when-not kind [v])) vs kinds)
        inside (vec (mapcat scalars-inside structured))
        points (vec (mapcat focus-points structured))
        point (when (seq points) (nth points (mod (quot ri 2) (count points))))
        recs (vec (mapcat records-inside structured))
        ;; a record alike but for one field to another: where a
        ;; tie-break decides, a trial is about it half the time
        twinned (twinned-records recs)
        ;; the record a trial is about: one with a twin half the
        ;; time, else the one its point sits in
        rec (if (and (seq twinned) (even? ri))
              (nth twinned (mod (quot ri 2) (count twinned)))
              (:rec point))
        ;; half the time a point's keys and value go to the law's
        ;; scalars in order, the last to its value: [t m] a line and a
        ;; member of it
        scalar-idx (vec (keep-indexed (fn [j k] (when k j)) kinds))
        path (:vals point)
        by-place (when (and point (odd? ri))
                   (into {} (map vector (reverse scalar-idx) (reverse path))))]
    {:inside inside :point point :rec rec :by-place by-place}))

(defn- scalar-pool
  "The [key value] pairs scalar variable nm, of kind, at place j, may take
  its value from in a trial about focus, and whether the trial relates
  it to its point: [pool related?]."
  [{:keys [inside point rec by-place]} tenv nm kind j focus? i]
  (let [own (keyword (clojure.core/name nm))
        of-rec (when (and kind rec) (filterv #(fits-kind? kind (second %)) (seq rec)))
        named (filterv #(= own (first %)) of-rec)
        compared (get-in tenv [:writ.spec/seeds :writ.spec/compares nm])
        near (filterv #(contains? compared (first %)) of-rec)
        ok (when kind (filterv #(fits-kind? kind (second %)) inside))
        named-anywhere (filterv #(= own (first %)) ok)
        ;; the record's own field of that name, or one the code
        ;; compares it with; else a field of that name
        ;; anywhere, else anything inside
        at-rec (cond (seq named) named (seq near) near)
        ;; the keys on the way to the point, and the point
        on-path (when (and kind point)
                  (not-empty (filterv #(fits-kind? kind (second %))
                                      (map (fn [x] [nil x]) (:vals point)))))
        placed (let [y (get by-place j :writ.spec/none)]
                 (when (and kind (not= :writ.spec/none y) (fits-kind? kind y)) [[nil y]]))
        pool (cond at-rec at-rec
                   (and focus? placed) placed
                   (and focus? on-path) on-path
                   (and (seq named-anywhere) (even? i)) named-anywhere
                   :else ok)]
    [pool (and focus? (or at-rec on-path))]))

(defn- related-value
  "Variable nm's value x in a trial about focus: a scalar related to the
  trial's point, or now and then to what is inside the other values;
  else x as drawn."
  [focus tenv focus? [x nm] kind [use? i off] j]
  (let [[pool related?] (scalar-pool focus tenv nm kind j focus? i)]
    ;; a trial about a point relates every scalar to it; the
    ;; others, as any trial, now and then
    (if (and kind (or related? use?) (seq pool))
      (let [y (second (nth pool (mod (quot i 2) (count pool))))]
        ;; an integer, or one either side of it: a `now` just
        ;; before an `:expires`, at it, or just past it
        (if (integer? y)
          (let [z (+ y off)] (if (and (= :nat kind) (neg? z)) y z))
          y))
      x)))

(defn related-gen
  "Generators for a law's variables, drawn together: half the trials are
  about one record inside the law's other values, every scalar -- a Nat,
  Int or Keyword -- a value of that record, and in the rest a scalar now
  and then is one. `(forall [s Stock, sku Nat, now Nat] ...)` asks after a lot's
  sku at a time near its expiry, a field of the scalar's own name first,
  an integer now and then one either side of it.  Drawn apart, a law
  almost never asks after a sku the stock holds, nor at a time one of
  its lots is live.  The choice is drawn beside the values, so they
  shrink as they would apart and the choice toward none."
  [bs tenv]
  (let [gens (mapv #(type->gen (second %) tenv) bs)
        kinds (mapv (fn [[_ t]] (scalar-kind t tenv)) bs)
        choice (gen/tuple (gen/frequency [[2 (gen/return false)] [1 (gen/return true)]])
                          gen/nat
                          (gen/elements [0 -1 1]))]
    (if (or (not-any? some? kinds) (every? some? kinds))
      gens
      [(gen/fmap
         (fn [[vs [focus? ri] choices]]
           (let [focus (trial-focus vs kinds ri)]
             (mapv (fn [xn kind ch j] (related-value focus tenv focus? xn kind ch j))
                   (map vector vs (map first bs)) kinds choices (range))))
         (gen/tuple (apply gen/tuple gens)
                    (gen/tuple (gen/frequency [[1 (gen/return false)] [1 (gen/return true)]]) gen/nat)
                    (apply gen/tuple (repeat (count bs) choice))))])))

(defn- evaluate-closed-law
  "A law with no variables, run once."
  [ctx name body]
  (let [r (holds (assoc ctx :vars []) body {})]
    (if (= :pass (:result r))
      {:law name :status :evaluated}
      {:law name :status :failed :counterexample {}
       :detail (or (:detail r) [[body "the hypothesis does not hold"]])})))

(defn- given-witness-holds?
  "Does the witness the spec gives an existential law take it?"
  [ctx body witness]
  (let [[ebs inner] (leading-exists body)
        xs (mapv first ebs)]
    (and (= (count xs) (count witness))
         (= :pass (:result (holds (assoc ctx :vars xs) inner (zipmap xs witness)))))))

(defn- search-witness
  "An existential law, its witness searched for: a witness is a
  counterexample to its negation, so test.check finds it and shrinks it
  to the simplest one.  The search stops at the first, so a rare one -- a
  pong game a point from won, with the ball past the paddle -- is looked
  for harder than a law is tested: at least witness-trials values."
  [ctx name body witness {:keys [trials seed max-size]}]
  (let [[ebs inner] (leading-exists body)
        xs (mapv first ebs)
        ctx* (assoc ctx :vars xs)
        res (tc/quick-check (max trials witness-trials)
              (prop/for-all* (mapv #(type->gen (second %) (:tenv ctx)) ebs)
                               (fn [& vs] (not= :pass (:result (holds ctx* inner (zipmap xs vs))))))
              :seed seed :max-size max-size)]
    (if (:pass? res)
      {:law name :status :failed :counterexample {} :seed (:seed res)
       :detail (cond-> [[(list 'exists (vec (apply concat ebs)) '...)
                         (str "no witness among " (:num-tests res) " generated values")]]
                 ;; one the spec gave and the law did not take: say so,
                 ;; or a wrong one looks like none at all
                 witness (conj [(list 'exists (vec (apply concat ebs)) '...)
                                (str "the witness the graph gives, " (pr-str witness) ", is not one"
                                     (when (not= (count xs) (count witness))
                                       (str ": it has " (count witness) " values for "
                                            (count xs) " variables")))]))}
      {:law name :status :witnessed :seed (:seed res)
       :witness (zipmap xs (get-in res [:shrunk :smallest]))})))

(defn- budget-stop
  "Trial result r, when it failed because the law's search budget is spent
  (writ.spec.state-search/budget-spent?): a search, or the runs sampled in
  its place, that could not finish."
  [r]
  (when (and (= :fail (:result r)) (ss/budget-spent?)
             (some (fn [[_ v]] (and (string? v) (str/includes? v ss/search-cut-off-note))) (:detail r)))
    r))

(defn- trial-holds?
  "Does a universal law's body hold on one trial's vals?  A passing trial
  counts its atoms, and a discarded one its hypothesis atoms.  A trial
  stopped by the law's spent budget is no failure of the law: every one
  after it stops too, whatever its input, so it is not shrunk; the first
  is kept in stop, and the law is inconclusive on it unless another trial
  fails outright."
  [ctx* body vars {:keys [atoms hyp-atoms counts discards stop tried]} vals]
  (let [r (holds ctx* body (zipmap vars vals))
        n (swap! tried inc)]
    (case (:result r)
      :pass (do (count-atoms! ctx* atoms counts (zipmap vars vals)) true)
      ;; a trial its hypothesis refused still shows
      ;; how the hypothesis came out, and only that:
      ;; the conclusion's clauses were not in play
      :discard (do (swap! discards inc)
                   (count-atoms! ctx* (filter hyp-atoms atoms) counts (zipmap vars vals))
                   true)
      (if (budget-stop r)
        (do (compare-and-set! stop nil {:vals vals :detail (:detail r) :trial n}) true)
        false))))

(defn- budget-detail
  "The detail of trial stop (trial-holds?), its note saying the budget is the
  law's trials', not its input's alone."
  [{:keys [detail trial]}]
  (mapv (fn [[t v]]
          [t (if (and (string? v) (str/includes? v ss/search-cut-off-note))
               (str v (if (> trial 1)
                        (str "; the law's trials share that budget, and the " (dec trial) " trials before it spent part of it")
                        ""))
               v)])
        detail))

(defn- forall-outcome
  "A universal law's result from test.check's res."
  [ctx* name body vars res {:keys [counts discards unpack stop]}]
  (cond
    (not (:pass? res))
    (let [small (zipmap vars (unpack (get-in res [:shrunk :smallest])))]
      {:law name :status :failed
       :counterexample small
       :original (zipmap vars (unpack (:fail res)))
       :trial (:num-tests res) :seed (:seed res)
       :detail (:detail (holds ctx* body small))})

    ;; the budget ran out on a trial (writ.spec.behaviour-run/inconclusive reads it)
    @stop
    (let [x (zipmap vars (:vals @stop))]
      {:law name :status :failed :counterexample x :original x
       :trial (:trial @stop) :seed (:seed res) :budget-stop true
       :detail (budget-detail @stop)})

    (= @discards (:num-tests res))
    {:law name :status :failed :counterexample {} :seed (:seed res) :no-hypothesis true
     :detail [[body (str "the hypothesis never held in " (:num-tests res) " trials")]]}

    :else
    {:law name :status :tested :trials (:num-tests res) :seed (:seed res)
     :discarded @discards :coverage @counts}))

(def ^:private searching
  "The fns a law calls to search or sample every run from a state (writ.spec.behaviour-run,
  .liveness, .behaviour-induction): each start costs a search of its own, its budget's worth
  where the states never end."
  '#{no-deadlock? env-takes? pattern-holds? holds-from? holds-on-runs?})

(defn- searches?
  "Does law body search the runs from its values (searching)?"
  [body]
  (boolean (some #(and (symbol? %) (contains? searching (symbol (name %)))) (tree-seq coll? seq body))))

(defn- test-forall-law
  "A universal law, tested on generated values of its variables bs."
  [ctx name bs body {:keys [trials seed max-size]}]
  (let [vars (mapv first bs)
        ctx* (assoc ctx :vars vars)
        discards (atom 0)
        {:keys [atoms hyp-atoms]} (law-atom-parts body vars)
        counts (atom {})
        ;; a record type is open: its values now and then hold a key it does not name.  A law
        ;; that searches the runs from them draws those from a few, of every kind, fixed by
        ;; its seed: each distinct start is a search of its own (writ-c7d.102, writ-c7d.125)
        gens (binding [wgen/*other-keys* (if (searches? body) (wgen/search-pool (hash [seed (str name)])) true)]
               (related-gen bs (:tenv ctx)))
        ;; drawn together, the values come as one vector
        together? (not= (count gens) (count bs))
        st {:atoms atoms :hyp-atoms hyp-atoms :counts counts :discards discards
            :stop (atom nil) :tried (atom 0)
            :unpack #(if together? (first %) %)}
        res (tc/quick-check trials
                            (prop/for-all* gens
                                           (fn [& vals]
                                             (trial-holds? ctx* body vars st (if together? (first vals) vals))))
                            :seed seed :max-size max-size)]
    (forall-outcome ctx* name body vars res st)))

(declare test-law*)

(defn test-law
  "Law's trials, its searches of a behaviour graph's states sharing one budget
  (writ.spec.state-search/with-budget, of ctx's :search, the check's option), and the runs
  it samples drawn from its seed (with-samples).  With no :seed one is made here, as
  test.check would, so the seed the result reports replays its samples too."
  [ctx law opts]
  (let [seed (or (:seed opts) (System/currentTimeMillis))]
    (ss/with-budget (:search ctx)
      (fn [] (scope/with-samples seed #(test-law* ctx law (assoc opts :seed seed)))))))

(defn- test-law*
  [ctx {:keys [name prop witness termination]} opts]
  (let [[bs body] (leading-foralls prop)]
    (cond
      ;; closed: run it once, except a termination law, which needs a proof
      (and (empty? bs) (not (quant? body)) (not termination))
      (evaluate-closed-law ctx name body)

      ;; an existential with a witness the spec gives: that one, first
      (and (empty? bs) (head? body "exists") witness (given-witness-holds? ctx body witness))
      (let [[ebs] (leading-exists body)]
        {:law name :status :witnessed :witness (zipmap (map first ebs) witness)})

      (and (empty? bs) (head? body "exists"))
      (search-witness ctx name body witness opts)

      :else
      (test-forall-law ctx name bs body opts))))
