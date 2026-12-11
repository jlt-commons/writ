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
