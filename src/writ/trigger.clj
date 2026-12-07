(ns writ.trigger
  "Syntactic matching for explicit collection-quantifier triggers.")

(defn- fail! [msg data]
  (throw (ex-info (str "Writ: " msg) (merge {:trigger/error true} data))))

(defn- check-call! [pattern env]
  (when (and (seq? pattern) (symbol? (first pattern)) (:known-pure env)
             (not (contains? (:known-pure env) (first pattern))))
    (fail! (str "trigger pattern names unknown value `" (first pattern) "`")
           {:name (first pattern)})))

(defn- same? [env a b]
  (if-let [eq (:equal env)]
    (eq a b)
    (= a b)))

(defn match-term [pattern key env]
  (let [vars (set (:vars env))
        bindings (or (:bindings env) {})]
    (cond
      (contains? vars pattern)
      (if-let [[_ bound] (find bindings pattern)]
        (when (same? env bound key) bindings)
        (assoc bindings pattern key))

      (= pattern key)
      bindings

      (and (seq? pattern) (seq? key))
      (do
        (check-call! pattern env)
        (when (= (count pattern) (count key))
          (reduce (fn [bs [p k]]
                    (when bs (match-term p k (assoc env :bindings bs))))
                  bindings
                  (map vector pattern key))))

      (and (vector? pattern) (vector? key) (= (count pattern) (count key)))
      (reduce (fn [bs [p k]]
                (when bs (match-term p k (assoc env :bindings bs))))
              bindings
              (map vector pattern key))

      (and (map? pattern) (map? key) (= (count pattern) (count key)))
      (reduce (fn [bs [pk pv]]
                (when (and bs (contains? key pk))
                  (match-term pv (get key pk) (assoc env :bindings bs))))
              bindings
              pattern)

      :else nil)))

(defn match-pattern [terms keys env]
  (when (= (count terms) (count keys))
    (reduce (fn [bs [pattern key]]
              (when bs (match-term pattern key (assoc env :bindings bs))))
            {}
            (map vector terms keys))))

(defn covered? [patterns levels]
  (every?
    (fn [alternative]
      (and (= (count levels) (count alternative))
           (every? #(some #{%} (tree-seq coll? seq alternative)) levels)))
    patterns))
