(ns writ.solve
  "A certifying solver for linear integer arithmetic with uninterpreted
  functions, quantifier free.

  A formula is plain data:

    terms     integers, symbols, [:+ t ...] [:- t u ...] [:neg t]
              [:* k t] (k an integer), [:mod t k] [:quot t k] (as in
              clojure.core, k a nonzero integer), [:abs t] [:max t u]
              [:min t u] [:ite p t u], [:app f t ...]
    formulas  true false, boolean symbols, [:and p ...] [:or p ...]
              [:not p] [:=> p q] [:iff p q], [:= t u ...] [:distinct t ...]
              [:< t u ...] [:<= t u ...] [:> t u ...] [:>= t u ...],
              [:papp p t ...]

  with declarations {x :int, b :bool, f [:fn 2], p [:pred 1]}; an
  undeclared symbol is an integer in a term and a boolean in a formula.

  `check` answers :sat with a model, :unsat with a certificate, or
  :unknown when its budget runs out.  The search that finds either is
  not trusted: `verify` checks a certificate without it, with only
  writ.solve.pre and writ.solve.cert, and a model is checked by `eval-formula`."
  (:require [writ.solve.pre :as pre]
            [writ.solve.search :as search]
            [writ.solve.cdcl :as cdcl]
            [writ.solve.simplex :as simplex]
            [writ.solve.cert :as cert]))

(def default-budget 20000)

(defn- model
  "The values of the formula's own variables, and a finite map with a
  default for each of its fns and predicates."
  [f decls apps {:keys [assign values]}]
  (let [value-of #(get values % 0)
        empty-fn (fn [kind] {:map {} :default (if (= :fn kind) 0 false)})
        declared (into {} (for [[g d] decls :when (vector? d)] [g (empty-fn (first d))]))
        fns (reduce (fn [m {:keys [kind f args var]}]
                      (update m f (fn [i] (assoc-in (or i (empty-fn kind))
                                                    [:map (mapv #(pre/lin-value % value-of) args)]
                                                    (if (= :fn kind)
                                                      (value-of var)
                                                      (contains? assign [:bool var true]))))))
                    declared apps)
        bool? (fn [x] (or (= :bool (get decls x))
                          (contains? assign [:bool x true]) (contains? assign [:bool x false])))]
    (into fns
          (for [x (into #{} (filter symbol?) (tree-seq vector? seq f))
                :when (not (contains? fns x))]
            [x (if (bool? x) (contains? assign [:bool x true]) (value-of x))]))))

(def ^:private max-clauses
  "The most clauses a check searches; past it, :unknown at once.  Every
  formula the benches prove has under 6000."
  15000)

(def ^:private max-rounds
  "The most searches one check makes, adding congruence between them."
  6)

(defn- broken-pairs
  "[i j] of the applications of one fn that solver result r gives equal
  arguments and different results, i < j, none of them in seen."
  [apps {:keys [assign values]}]
  (let [value-of #(get values % 0)
        result (fn [{:keys [kind var]}] (if (= :fn kind) (value-of var) (contains? assign [:bool var true])))]
    (fn [seen]
      (vec (for [[_ group] (group-by (fn [[_ a]] [(:kind a) (:f a)]) (map-indexed vector apps))
                 [_ same-args] (group-by (fn [[_ a]] (mapv #(pre/lin-value % value-of) (:args a))) group)
                 :when (next same-args)
                 :let [[[i a] & more] same-args]
                 [j b] more
                 :when (and (not= (result a) (result b)) (not (contains? seen [i j])))]
             [i j])))))

(declare check-clauses)

(defn check
  "Is formula f satisfiable?  {:result :sat :model m}, {:result :unsat
  :certificate c} or {:result :unknown :reason s}.  opts: :budget, the
  most decisions and conflicts to make, :engine, :cdcl (clause
  learning, the default) or :dpll (the tree search, kept for comparison),
  and :congruence false, which leaves out that equal arguments give
  equal results: its :unsat holds of the formula, its :sat may not."
  [f decls opts]
  (let [{:keys [clauses] :as pp} (pre/preprocess f decls {:congruence false})]
    (if (> (count clauses) (or (:max-clauses opts) max-clauses))
      {:result :unknown :reason (str (count clauses) " clauses, past the most a check searches")}
      (check-clauses f decls opts pp))))

(defn- check-clauses
  [f decls opts {:keys [clauses apps]}]
  (let [apps (vec apps)
        budget (or (:budget opts) default-budget)
        ;; one budget for every round: a round that finds a model spends
        ;; what it searched, and the next has what is left
        left (atom budget)
        ;; the decisions and conflicts the rounds made, which :spent reports
        spent (atom 0)
        ;; the rounds are one search: each adds its pairs' clauses to what the one before
        ;; learned (cdcl/solve!), rather than starting over
        ss (cdcl/session)
        run (fn [cls new]
              (let [b (max 1 @left)
                    sopts {:budget b :max-pivots (* 100 (max b 100))}
                    r (if (= :dpll (:engine opts)) (search/solve cls sopts) (cdcl/solve! ss new sopts))]
                ;; each round costs at least a fortieth: a search from the
                ;; start, so a run of cheap rounds ends too
                (swap! left - (max (quot budget 40) (:spent r 0)))
                (swap! spent + (:spent r 0))
                r))]
    (try
      ;; congruence on demand, as SMT solvers add Ackermann's constraints
      ;; dynamically: search without them, and where the model gives two
      ;; applications of a fn equal arguments and different results, add
      ;; that pair's constraint and search again.  A certificate lists the
      ;; pairs, so the checker adds the same clauses
      (loop [cls clauses, new clauses, pairs [], seen #{}, rounds 0]
        (let [r (run cls new)]
          (if (:sat r)
            (let [broken (if (false? (:congruence opts)) [] ((broken-pairs apps r) seen))]
              (cond
                ;; with {:congruence false} a model may give one fn two
                ;; results at equal arguments: for a caller that wants only
                ;; to hear :unsat, which holds of the full formula too
                (empty? broken) {:result :sat :model (model f decls apps r)}
                ;; every proof of the benches takes one round; a model that
                ;; keeps breaking congruence is left unknown
                (or (<= @left 0) (>= rounds max-rounds)) {:result :unknown :reason "the budget ran out adding congruence"}
                :else (let [added (vec (mapcat (fn [[i j]] (pre/congruence-clauses (apps i) (apps j))) broken))]
                        (recur (into cls added) added (into pairs broken) (into seen broken) (inc rounds)))))
            {:result :unsat :spent @spent
             :certificate {:claim :unsat
                                          :congruence pairs
                                          :proof (if (:lemmas r) {:lemmas (:lemmas r)} (:proof r))}})))
      (catch clojure.lang.ExceptionInfo e
        (if (or (::search/budget (ex-data e)) (::simplex/budget (ex-data e)))
          {:result :unknown :reason (ex-message e)}
          (throw e))))))

(defn valid?
  "Is formula f true in every model?  {:result :valid :certificate c},
  {:result :invalid :model m} (a counter-model) or {:result :unknown}."
  [f decls opts]
  (let [r (check [:not f] decls opts)]
    (case (:result r)
      :unsat {:result :valid :certificate (assoc (:certificate r) :claim :valid)}
      :sat {:result :invalid :model (:model r)}
      r)))

(defn verify
  "True when certificate c proves what it claims of f: that f is
  unsatisfiable, or valid.  Throws ex-info naming the wrong step
  otherwise.  It runs no search."
  [f decls c]
  (cert/verify f decls c))

;; --- evaluation ----------------------------------------------------------------

(declare eval-formula)

(defn eval-term
  "The value of integer term t in model m."
  [t m]
  (let [ev #(eval-term % m)]
    (cond
      (integer? t) t
      (symbol? t) (let [v (get m t 0)] (if (integer? v) v 0))
      :else
      (let [[op & args] t]
        (case op
          :+ (reduce + 0 (map ev args))
          :- (apply - (map ev args))
          :neg (- (ev (first args)))
          :* (reduce * 1 (map ev args))
          :mod (mod (ev (first args)) (second args))
          :quot (quot (ev (first args)) (second args))
          :abs (abs (ev (first args)))
          :max (max (ev (first args)) (ev (second args)))
          :min (min (ev (first args)) (ev (second args)))
          :ite (if (eval-formula (first args) m) (ev (second args)) (ev (nth args 2)))
          :app (let [{fm :map d :default} (get m (first args))]
                 (get fm (mapv ev (rest args)) (or d 0))))))))

(defn eval-formula
  "The truth of formula f in model m: a map of variables to values, and
  of fns and predicates to {:map {args value} :default value}."
  [f m]
  (let [ev #(eval-formula % m)
        terms #(map (fn [t] (eval-term t m)) %)]
    (cond
      (boolean? f) f
      (symbol? f) (true? (get m f))
      :else
      (let [[op & args] f]
        (case op
          :and (every? ev args)
          :or (boolean (some ev args))
          :not (not (ev (first args)))
          :=> (or (not (ev (first args))) (ev (second args)))
          :iff (= (ev (first args)) (ev (second args)))
          := (apply = (terms args))
          :distinct (apply distinct? (terms args))
          :< (apply < (terms args))
          :<= (apply <= (terms args))
          :> (apply > (terms args))
          :>= (apply >= (terms args))
          :papp (let [{pm :map d :default} (get m (first args))]
                  (true? (get pm (vec (terms (rest args))) (boolean d)))))))))
