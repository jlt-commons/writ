(ns writ.multi
  "A multimethod whose methods are all in its namespace, read as one fn
  that dispatches with case.

    (defmulti area first)
    (defmethod area :square [[_ side]] (* side side))
    (defmethod area :rect [[_ w h]] (* w h))

  is read as

    (defn area [arg0]
      (case (first arg0)
        :square (let [[_ side] arg0] (* side side))
        :rect (let [[_ w h] arg0] (* w h))))

  in the place of its last defmethod.  A :default method is the case's
  default; with none, a value no method takes throws, as the multimethod
  does.  So the static rules, the types and the prover see one fn: a case
  on a data type's tag must cover every constructor, a method that calls
  the multimethod is a recursive call to check for descent, and the
  prover unfolds it as any fn.

  The reading holds because dispatch values are literals -- keywords,
  strings, numbers, booleans, nil, characters and vectors of them --
  for which a multimethod's isa? is =, with no hierarchy.  A class or
  other symbol as a dispatch value, a :hierarchy, methods of more than
  one arity or of different arities, a variadic method, and a defmethod
  of a multimethod the namespace does not define are refused.  Methods
  added from another namespace are not seen."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]))

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(defn- head? [f h] (and (seq? f) (= h (first f))))

(defn- multi-parts [f]
  (let [[_ nm & tail] f
        [doc tail] (if (string? (first tail)) [(first tail) (rest tail)] [nil tail])
        [attrs tail] (if (map? (first tail)) [(first tail) (rest tail)] [nil tail])
        [dispatch & opts] tail]
    (when-not (and (symbol? nm) (seq tail))
      (fail! "`defmulti` is (defmulti name dispatch-fn), had: " (pr-str f)))
    (when (odd? (count opts))
      (fail! "`defmulti " nm "` has an option with no value: " (pr-str opts)))
    (let [o (apply hash-map opts)]
      (when (contains? o :hierarchy)
        (fail! "`defmulti " nm "` names a hierarchy; writ reads dispatch on literal values, by =, only"))
      (when-let [bad (seq (remove #{:default} (keys o)))]
        (fail! "`defmulti " nm "` has options " (pr-str bad) "; writ reads :default only"))
      {:name nm :doc doc :attrs attrs :dispatch dispatch :default (get o :default :default)})))

(defn- literal-value? [v]
  (or (keyword? v) (string? v) (number? v) (boolean? v) (nil? v) (char? v)
      (and (vector? v) (every? literal-value? v))))

(defn- method-parts [f]
  (let [[_ nm dv & tail] f
        tail (if (symbol? (first tail)) (rest tail) tail)]
    (when-not (symbol? nm)
      (fail! "`defmethod` is (defmethod name dispatch-value [params] body), had: " (pr-str f)))
    (when-not (literal-value? dv)
      (fail! "`defmethod " nm " " (pr-str dv) "`: the dispatch value is not a literal; writ reads "
             "dispatch on keywords, strings, numbers, booleans, nil, characters and vectors of them"))
    (when-not (vector? (first tail))
      (fail! "`defmethod " nm " " (pr-str dv) "` has more than one arity; writ reads methods of one"))
    (when (some #{'&} (first tail))
      (fail! "`defmethod " nm " " (pr-str dv) "` is variadic; writ reads methods of fixed arity"))
    {:name nm :value dv :params (first tail) :body (rest tail)}))

(defn- arg-names
  "The generated fn's params: the methods' own name at a place where they
  all agree on a plain symbol, else argI, made unique among the bodies."
  [methods n]
  (let [used (set (filter symbol? (mapcat #(tree-seq coll? seq (cons (:params %) (:body %))) methods)))
        fresh (fn [i] (first (remove used (iterate #(symbol (str % "_")) (symbol (str "arg" i))))))]
    (vec (for [i (range n)
               :let [ps (distinct (map #(nth (:params %) i) methods))]]
           (if (and (= 1 (count ps)) (symbol? (first ps)) (not= '_ (first ps)))
             (first ps)
             (fresh i))))))

(defn- dispatch-form
  "The form computing the dispatch value of args."
  [d args]
  (cond
    (and (head? d 'fn) (vector? (second d)) (every? symbol? (second d))
         (= (count (second d)) (count args)) (= 3 (count d)))
    (walk/postwalk-replace (zipmap (second d) args) (nth d 2))

    :else (apply list d args)))

(defn- branch
  "A method's body, its params bound to args."
  [{:keys [params body]} args]
  (let [bs (vec (mapcat (fn [p a] (when-not (= p a) [p a])) params args))]
    (if (empty? bs)
      (if (next body) (cons 'do body) (first body))
      (apply list 'let bs body))))

(defn- one-fn
  "The defn multimethod m with methods reads as."
  [{:keys [name doc attrs dispatch default]} methods]
  (when (empty? methods)
    (fail! "`defmulti " name "` has no methods in the namespace"))
  (let [arities (distinct (map (comp count :params) methods))]
    (when (next arities)
      (fail! "`defmulti " name "`'s methods take different arities: "
             (str/join ", " (sort arities)))))
  (when-let [d (first (for [[v c] (frequencies (map :value methods)) :when (> c 1)] v))]
    (fail! "`defmulti " name "` has two methods for " (pr-str d)))
  (let [n (count (:params (first methods)))
        args (arg-names methods n)
        {defaults true others false} (group-by #(= default (:value %)) methods)]
    (apply list 'defn name
           (concat (when doc [doc]) (when (seq attrs) [attrs])
                   [args
                    (apply list 'case (dispatch-form dispatch args)
                           (concat (mapcat (fn [m] [(:value m) (branch m args)]) others)
                                   (when-let [d (first defaults)] [(branch d args)])))]))))

(defn expand-forms
  "forms with each multimethod and its methods read as one defn, in the
  place of its last method."
  [forms]
  (if (not-any? #(head? % 'defmulti) forms)
    (do (when-let [m (first (filter #(head? % 'defmethod) forms))]
          (fail! "`defmethod " (second m) "` has no `defmulti " (second m) "` in the namespace"))
        forms)
    (let [multis (into {} (for [f forms :when (head? f 'defmulti)
                                :let [p (multi-parts f)]]
                            [(:name p) p]))
          methods (group-by :name (for [f forms :when (head? f 'defmethod)] (method-parts f)))
          _ (doseq [nm (keys methods) :when (not (contains? multis nm))]
              (fail! "`defmethod " nm "` has no `defmulti " nm "` in the namespace"))
          _ (doseq [nm (keys multis) :when (not (contains? methods nm))]
              (fail! "`defmulti " nm "` has no methods in the namespace"))
          last-at (into {} (for [[i f] (map-indexed vector forms) :when (head? f 'defmethod)]
                             [(second f) i]))]
      (vec (keep-indexed
             (fn [i f]
               (cond
                 (head? f 'defmulti) nil
                 (head? f 'defmethod) (when (= i (get last-at (second f)))
                                        (one-fn (get multis (second f)) (get methods (second f))))
                 :else f))
             forms)))))

(defn multi-names
  "The names of the multimethods among forms."
  [forms]
  (set (keep #(when (and (head? % 'defmulti) (symbol? (second %))) (second %)) forms)))

(defn explain
  "Error text msg, its advice for a case written in code made advice for
  the methods of a multimethod among names."
  [msg names]
  (if-let [[_ f v] (when msg (re-find #"`([^`]+)`: the `case` on `[^`]+` \([^)]*\) does not handle (\S+?); add a clause for it, or a default" msg))]
    (if (contains? names (symbol f))
      (str/replace msg "add a clause for it, or a default"
                   (str "add a `defmethod " f " " v "`, or a :default method"))
      msg)
    msg))
