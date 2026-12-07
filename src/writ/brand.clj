(ns writ.brand
  "Nominal types: a brand is a type with its base type's values that no
  other brand stands in for.  (brand Cents Nat) and (brand Qty Nat) are
  both naturals, but a Qty passed where a Cents is expected is a mistake
  the type check catches, as Effect's Brand catches it in TypeScript.

  The check follows where a value comes from: a parameter of a branded
  type, a local bound to one, the result of a signed fn that returns one,
  and a record's field of one.  A value of one brand that reaches a place
  that expects another -- an argument, a record field, the fn's result --
  is reported.  A value of no brand, a literal or a sum, may go anywhere:
  plain Clojure has no constructor to put a brand on.")

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(def ^:private binding-forms '#{let let* loop loop* when-let if-let when-some if-some})

(def ^:private fn-forms '#{fn fn*})

(defn- rec-type? [t] (and (map? t) (every? keyword? (keys t))))

(defn- head [f] (when (and (seq? f) (symbol? (first f))) (symbol (name (first f)))))

(declare type-of)

(defn- bind
  "env with let-style bindings bs added: a symbol bound to a value of a
  known type has it, any other bound name is forgotten."
  [env bs sigs]
  (reduce (fn [env [b v]]
            (if (symbol? b)
              (if-let [t (type-of v env sigs)] (assoc env b t) (dissoc env b))
              (apply dissoc env (filter symbol? (tree-seq coll? seq b)))))
          env (partition 2 bs)))

(defn- tails
  "The forms whose value is form's value, each with the env it is read
  in: through if, when, cond, case, do and the body of a let."
  [form env sigs]
  (let [h (head form)]
    (cond
      (= 'if h) (mapcat #(tails % env sigs) (drop 2 form))
      (contains? '#{do when when-not} h) (tails (last form) env sigs)
      (contains? binding-forms h) (tails (last form) (bind env (second form) sigs) sigs)
      (= 'cond h) (mapcat #(tails % env sigs) (take-nth 2 (rest (rest form))))
      (= 'case h) (let [cs (drop 2 form)]
                    (mapcat #(tails % env sigs)
                            (concat (take-nth 2 (rest cs)) (when (odd? (count cs)) [(last cs)]))))
      :else [[form env]])))

(declare type-of)

(defn- tuple-index
  "The position (h coll i?) reads from a tuple, or nil."
  [h form]
  (case h
    first 0
    second 1
    nth (when (integer? (nth form 2 nil)) (nth form 2))
    nil))

(defn- element-read
  "The type of an element read by (h coll ...) from a collection of type
  t, or nil."
  [h form t]
  (when (seq? t)
    (case (first t)
      (List Vec Set) (when-not (= 'get h) (second t))
      Map (when (= 'get h) (nth t 2))
      Tuple (let [i (tuple-index h form)]
              (when (and i (< i (count (rest t)))) (nth (rest t) i)))
      nil)))

(defn- field-read
  "The type of a record field form reads, (:k x) or (get x :k), or nil
  when it reads none."
  [form env sigs]
  (let [h (head form)]
    (cond
      (and (keyword? (first form)) (= 2 (count form)))
      (let [t (type-of (second form) env sigs)] (when (rec-type? t) (get t (first form))))
      (and (= 'get h) (= 3 (count form)) (keyword? (nth form 2)))
      (let [t (type-of (second form) env sigs)] (when (rec-type? t) (get t (nth form 2)))))))

(defn- tails-type
  "The one type every tail of form has, or nil."
  [form env sigs]
  (let [ts (tails form env sigs)]
    (when-not (= [form] (map first ts))
      (let [ys (distinct (map (fn [[t e]] (type-of t e sigs)) ts))]
        (when (= 1 (count ys)) (first ys))))))

(defn- call-type
  "The type of a call form's value, or nil."
  [form env sigs]
  (let [h (head form)]
    (cond
      (contains? sigs h) (:ret (get sigs h))
      (field-read form env sigs) (field-read form env sigs)
      (contains? '#{assoc dissoc update conj disj into} h) (type-of (second form) env sigs)
      ;; an element read from a collection of a known element type
      (contains? '#{first second last peek nth get ffirst} h)
      (element-read h form (type-of (second form) env sigs))
      :else (tails-type form env sigs))))

(defn- type-of
  "The spec type form's value is known to have, or nil."
  [form env sigs]
  (cond
    (symbol? form) (get env form)
    (seq? form) (call-type form env sigs)
    :else nil))

(defn- show [form] (pr-str form))

(defn- shadow [env syms] (apply dissoc env syms))

(defn- bound-syms [b]
  (cond (symbol? b) [b]
        (coll? b) (filter symbol? (tree-seq coll? seq b))
        :else []))

(defn- clash?
  "Does a value of type act carry a brand where exp expects another, at
  any depth: (Vec Qty) where (Vec Cents) is expected?"
  [exp act brands]
  (cond
    (and (contains? brands exp) (contains? brands act)) (not= exp act)
    (and (seq? exp) (seq? act) (= (first exp) (first act)) (= (count exp) (count act)))
    (boolean (some true? (map #(clash? %1 %2 brands) (rest exp) (rest act))))
    (and (rec-type? exp) (rec-type? act))
    (boolean (some (fn [[k t]] (and (contains? act k) (clash? t (get act k) brands))) exp))
    :else false))

(defn- elem-type
  "The element type of a List, Vec or Set type, or nil."
  [t]
  (when (and (seq? t) (contains? '#{List Vec Set} (first t))) (second t)))

(defn- against!
  "form's value goes where type exp is expected; where names the place."
  [exp form env {:keys [sigs brands ctors] :as ctx} where]
  (doseq [[t e] (tails form env sigs)]
    (let [act (type-of t e sigs)]
      (cond
        (and act (clash? exp act brands))
        (fail! where " must be a " (show exp) ", but is `" (show t) "`, a " (show act)
               ": two brands are never the same, even of one base type")
        (and (rec-type? exp) (map? t))
        (doseq [[k v] t :when (contains? exp k)]
          (against! (get exp k) v e ctx (str where ", field " k)))
        ;; a data value written out, [:Ctor field ...]
        (and (vector? t) (keyword? (first t)) (contains? (get ctors exp) (first t)))
        (doseq [[i [ft v]] (map-indexed vector (map vector (get-in ctors [exp (first t)]) (rest t)))]
          (against! ft v e ctx (str where ", field " (inc i) " of " (first t))))
        (and (seq? exp) (= 'Tuple (first exp)) (vector? t))
        (doseq [[i [ft v]] (map-indexed vector (map vector (rest exp) t))]
          (against! ft v e ctx (str where ", element " (inc i))))
        (and (elem-type exp) (or (vector? t) (set? t)))
        (doseq [[i v] (map-indexed vector t)]
          (against! (elem-type exp) v e ctx (str where ", element " (inc i))))))))

(defn- check-elements!
  "Each element added by a conj, disj or cons call goes into its
  collection's element type."
  [form h env {:keys [sigs fname] :as ctx}]
  (when (contains? '#{conj disj} h)
    (when-let [et (elem-type (type-of (second form) env sigs))]
      (doseq [x (drop 2 form)]
        (against! et x env ctx (str "in `" fname "`, an element of `" (show (second form)) "`")))))
  (when (= 'cons h)
    (when-let [et (elem-type (type-of (nth form 2 nil) env sigs))]
      (against! et (second form) env ctx (str "in `" fname "`, an element of `" (show (nth form 2)) "`")))))

(defn- check-assoc!
  "Each value an assoc puts in a map or record goes into its value or
  field type."
  [form h env {:keys [sigs fname] :as ctx}]
  (when (and (= 'assoc h) (odd? (count (rest form))))
    (let [t (type-of (second form) env sigs)
          kvs (partition 2 (drop 2 form))]
      (when (and (seq? t) (= 'Map (first t)))
        (doseq [[_ v] kvs]
          (against! (nth t 2) v env ctx (str "in `" fname "`, a value of `" (show (second form)) "`"))))
      (when (rec-type? t)
        (doseq [[k v] kvs :when (contains? t k)]
          (against! (get t k) v env ctx (str "in `" fname "`, field " k " of `" (show (second form)) "`")))))))

(defn- check-args!
  "Each argument of a call to a signed fn goes into its param type."
  [form h env {:keys [sigs params fname] :as ctx}]
  (when (contains? sigs h)
    (let [ps (:params (get sigs h))
          names (get params h)]
      (doseq [[i [exp a]] (map-indexed vector (map vector ps (rest form)))]
        (against! exp a env ctx
                  (str "in `" fname "`, `" h "` argument " (inc i)
                       (when-let [n (get names i)] (str " (" n ")"))))))))

(declare walk!)

(defn- walk-seq!
  "walk! of a list form."
  [form env {:keys [sigs] :as ctx}]
  (let [h (head form)]
    (cond
      (= 'quote h) nil
      (contains? fn-forms h)
      (let [body (drop-while #(not (vector? %)) form)]
        (walk! (cons 'do (rest body)) (shadow env (bound-syms (first body))) ctx))
      (contains? binding-forms h)
      (let [[_ bs & body] form
            env* (reduce (fn [env [b v]]
                           (walk! v env ctx)
                           (bind env [b v] sigs))
                         env (partition 2 bs))]
        (doseq [b body] (walk! b env* ctx)))
      :else
      (do
        (doseq [x (rest form)] (walk! x env ctx))
        (check-args! form h env ctx)
        (check-elements! form h env ctx)
        (check-assoc! form h env ctx)))))

(defn- walk!
  "Check every place inside form a branded value can go wrong."
  [form env ctx]
  (cond
    (seq? form) (walk-seq! form env ctx)
    (coll? form) (doseq [x form] (walk! x env ctx))
    :else nil))

(defn- defn-parts [f]
  (let [[_ nm & tail] f
        tail (if (string? (first tail)) (rest tail) tail)
        tail (if (map? (first tail)) (rest tail) tail)]
    {:name nm :params (first tail) :body (rest tail)}))

(defn- ctor-fields
  "data type name -> constructor keyword -> its field types, of the
  spec's data forms."
  [data-forms]
  (into {} (for [[_ nm & more] data-forms]
             [nm (into {} (for [c (if (vector? (first more)) (rest more) more)]
                            (if (seq? c)
                              [(keyword (name (first c))) (vec (rest c))]
                              [(keyword (name c)) []])))])))

(defn- check-defn!
  "Check one defn's body against its signature sig."
  [{:keys [name params body]} sig ctx]
  (let [env (into {} (for [[p t] (map vector params (:params sig))
                           :when (and (symbol? p) (not= '& p) t)]
                       [p t]))
        ctx (assoc ctx :fname name)
        body (cons 'do body)]
    (walk! body env ctx)
    (against! (:ret sig) body env ctx (str "the result of `" name "`"))))

(defn check!
  "Check the defns in forms against signatures sigs (name -> {:params
  :ret}, types unerased) for brand mix-ups; brands is the set of brand
  names; data-forms the spec's `data` forms, whose fields may be
  branded.  Throws with the first one found."
  [forms sigs brands & [data-forms]]
  (when (seq brands)
    (let [defns (keep #(when (and (seq? %) (contains? '#{defn defn-} (head %))) (defn-parts %)) forms)
          params (into {} (for [{:keys [name params]} defns :when (vector? params)]
                            [name (vec (take-while #(not= '& %) params))]))
          ctx {:sigs sigs :brands brands :params params :ctors (ctor-fields data-forms)}]
      (doseq [{:keys [name params] :as d} defns
              :let [sig (get sigs name)]
              :when (and sig (vector? params))]
        (check-defn! d sig ctx)))))
