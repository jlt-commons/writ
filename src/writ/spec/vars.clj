(ns writ.spec.vars
  "State variables of a behaviour spec: the atoms, refs and volatiles of its target that the
  spec declares with `vars`, each with a shape.  A graph's state is then the position, the
  value passed along and the values of these vars, as a TLA+ spec's state is its variables.

  At run time a law sets the vars for its body (`with-vars`) and reads them (`vars-now`);
  the kernel route reads the same forms as state passing (writ.lean.clj-model.state).")

(defn set-var!
  "Set the reference var v holds to x."
  [v x]
  (let [r @v]
    (cond (instance? clojure.lang.Atom r) (reset! r x)
          (instance? clojure.lang.Volatile r) (vreset! r x)
          (instance? clojure.lang.Ref r) (dosync (ref-set r x))
          :else (throw (ex-info (str "writ: `" (:name (meta v)) "` holds no atom, ref or volatile") {:var v})))))

(def ^:private lock (Object.))

(defn with-vars*
  "(f) with each var of vs ([[var value] ...]) set to its value, each put back as it was
  after."
  [vs f]
  (locking lock
    (let [old (mapv (fn [[v _]] [v @@v]) vs)]
      (try (doseq [[v x] vs] (set-var! v x))
           (f)
           (finally (doseq [[v x] old] (set-var! v x)))))))

(defn- var-sym
  "The symbol of a var as a law names it: itself, or (deref (var s)), as writ.spec.laws
  reads a private var of the target."
  [x]
  (if (and (seq? x) (= 'deref (first x)) (seq? (second x)) (= 'var (first (second x))))
    (second (second x))
    x))

(defmacro with-vars
  "body with each declared var set to a value: (with-vars [cash 10 sales 0] body)."
  [bindings & body]
  `(with-vars* ~(vec (for [[v x] (partition 2 bindings)] `[(var ~(var-sym v)) ~x])) (fn [] ~@body)))

(defmacro vars-now
  "The map of the vars' values now, each keyed by its name: (vars-now [cash sales])."
  [vs]
  (into {} (for [v vs] [(keyword (name (var-sym v))) `(deref (deref (var ~(var-sym v))))])))

(defn refs-of
  "The vars behaviour spec entry e declares, resolved in its target."
  [e]
  (vec (keep (fn [[sym]] (try (ns-resolve (the-ns (:target e)) sym) (catch Throwable _ nil)))
             (:behaviour-vars e))))

(defn values-of
  "{:name value} of the vars vs now, each keyed as vars-now keys it."
  [vs]
  (into {} (for [v vs] [(keyword (name (symbol v))) @@v])))

(defn isolated
  "(f) with the vars vs put back as they were after it, and no other law's run on them
  meanwhile: a law's terms, run alone to see what they give, must not leave the program's
  state changed, nor run while another law has set it."
  [vs f]
  (if (empty? vs) (f) (with-vars* (mapv (fn [v] [v @@v]) vs) f)))

;; --- the static check's reading ----------------------------------------------------------

(def ^:private ref-makers '#{atom ref volatile!})

(defn- op-of [f names]
  (when (and (seq? f) (symbol? (first f)) (contains? names (second f)))
    (let [h (first f)]
      (when (or (nil? (namespace h)) (= "clojure.core" (namespace h)))
        (symbol (name h))))))

(defn- var-def?
  "Is f the def of a var named in names to (atom x), (ref x) or (volatile! x)?"
  [names f]
  (and (seq? f) (= 'def (first f)) (contains? names (second f))
       (= 3 (count f)) (seq? (nth f 2)) (= 2 (count (nth f 2)))
       (contains? ref-makers (symbol (name (first (nth f 2)))))))

(defn- core-head? [h nm]
  (and (symbol? h) (= nm (name h)) (contains? #{nil "clojure.core"} (namespace h))))

(defn- purified-call
  "Call g, its parts purified, with an op on a named var read as the value it gives."
  [names g]
  (let [[_ x & args] g
        one? (= 1 (count args))]
    (case (op-of g names)
      deref (if (empty? args) x g)
      (swap! vswap! alter commute) (if (seq args) (list* (first args) x (rest args)) g)
      (reset! vreset! ref-set) (if one? (first args) g)
      swap-vals! (if (seq args) [x (list* (first args) x (rest args))] g)
      reset-vals! (if one? [x (first args)] g)
      (if (core-head? (first g) "dosync") (cons 'do (rest g)) g))))

(defn purified
  "Target form f as the static check reads it when the spec declares the vars named by
  `names` (simple symbols): each such var's def of (atom x), (ref x) or (volatile! x) is the
  def of x, a read of it its value, and an update the value it computes, so the types,
  arities and purity of the code are checked over the values the vars hold.  `dosync` is
  its body.  Anything else done with a var (a validator, a watch, an agent's send) is left
  as it is, effect code the check refuses."
  [names f]
  (cond
    (var-def? names f) (list 'def (second f) (purified names (second (nth f 2))))
    (seq? f) (purified-call names (apply list (map #(purified names %) f)))
    (vector? f) (mapv #(purified names %) f)
    (map? f) (into (empty f) (map (fn [[k v]] [(purified names k) (purified names v)])) f)
    (set? f) (into (empty f) (map #(purified names %)) f)
    :else f))
