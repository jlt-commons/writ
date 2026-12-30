(ns writ.lean.clj-model.destructure
  "Destructuring patterns of the kernel model's translator (writ.lean.clj-model.translate).

   Patterns are expanded by the host's own `clojure.core/destructure` (called, not copied), and
   its output is then checked binding by binding. Every init is either one of the source's own
   forms (a value or an `:or` default), a local bound earlier in the expansion, or a read the
   model covers: `seq`/`first`/`next`/`nth` (vector patterns), `get` (map patterns). The one
   sub-form that is not plain clojure.core is a map pattern's conversion of a seq argument
   (keyword arguments, Java interop since 1.11); it becomes `(if (seq? m) (throw nil) m)`: a
   seq destructured as a map is no claim. Anything else the expansion contains (the 1.13
   `:select`/`:missing`/`req!` directives, a future change of shape) is refused.")

(defn- seq-to-map?
  "Is `init` destructure's conversion of a seq bound to `g` into a map: `(if (seq? g) <interop> g)`
   (1.11, 1.12), `(if (instance? clojure.lang.ISeq g) <interop> g)` (1.13), or Jolt's
   `(if (seq? g) (… (apply hash-map g) …) g)`? `g` is a local bound earlier in the expansion
   (the JVM rebinds it, Jolt binds the map to a fresh local). Returns `g`, or nil."
  [bound init]
  (and (seq? init) (= 'if (first init)) (= 4 (count init))
       (let [[_ test then else] init
             g else]
         (and (contains? bound g)
              (seq? test)
              (or (= test (list 'clojure.core/seq? g))
                  (= test (list 'clojure.core/instance? 'clojure.lang.ISeq g)))
              (seq? then)
              (let [forms (tree-seq coll? seq then)]
                (or (some #{'clojure.lang.PersistentArrayMap/createAsIfByAssoc 'clojure.core/seq-to-map-for-destructuring} forms)
                    ;; Jolt: (if (next g) (if (odd? (count g)) (merge (apply hash-map (butlast g)) (last g))
                    ;;                      (apply hash-map g)) (if (seq g) (first g) (hash-map)))
                    (some #(= % (list (quote clojure.core/apply) (quote clojure.core/hash-map) g)) forms)))
              g))))

(defn- generated-read?
  "Is `init` one of the reads destructure emits over a local `g` bound earlier in the expansion?"
  [bound init]
  (and (seq? init)
       (let [[head g & more] init]
         (and (contains? bound g)
              (case head
                (clojure.core/seq clojure.core/first clojure.core/next) (empty? more)
                clojure.core/nth (and (= 2 (count more)) (nat-int? (first more)) (nil? (second more)))
                clojure.core/get (<= 1 (count more) 2)
                false)))))

(defn- source-forms
  "The forms of a binding vector the expansion may embed as they are: the inits and every
   `:or` default (by identity)."
  [bv]
  (let [forms (java.util.IdentityHashMap.)]
    (letfn [(walk [b]
              (cond (vector? b) (run! walk b)
                    (map? b) (do (when (map? (:or b)) (run! #(.put forms % true) (vals (:or b))))
                                 (run! walk (keys (dissoc b :or :as)))
                                 (run! walk (filter coll? (vals (dissoc b :or :as)))))
                    :else nil))]
      (doseq [[b v] (partition 2 bv)] (.put forms v true) (walk b)))
    forms))

(defn- check-vector-patterns!
  "Refuse a vector pattern with more than one form after `&` (other than a trailing `:as x`).
   The JVM's destructure rejects `[a & b c]`; Jolt's accepts it (c binds the first of the
   rest), so the check is made here."
  [form pattern refuse!]
  (cond
    (vector? pattern)
    (let [[before after] (split-with #(not= '& %) pattern)
          after (vec after)]
      (when (seq after)
        (let [tail (subvec after 1)
              ok? (or (= 1 (count tail))
                      (and (= 3 (count tail)) (= :as (nth tail 1))))]
          (when-not ok?
            (refuse! :destructuring form "only :as can follow the & parameter"))))
      (doseq [p (concat before (rest after))] (check-vector-patterns! form p refuse!)))
    (map? pattern)
    (doseq [[k v] pattern :when (not (keyword? k))] (check-vector-patterns! form k refuse!))))

(defn bindings
  "A binding vector with patterns → plain symbol bindings over modelled functions: the
   expansion of `clojure.core/destructure`, its seq-to-map conversion as no claim. `refuse!`
   (the translator's) is called with a reason and the form where the model does not cover it."
  [form bv refuse!]
  (when-not (and (vector? bv) (even? (count bv))) (refuse! :unmodelled-form form))
  (doseq [p (take-nth 2 bv)] (check-vector-patterns! form p refuse!))
  (let [expanded (try (destructure bv)
                      (catch Exception e (refuse! :destructuring form (ex-message e))))
        own (source-forms bv)]
    (loop [out [] bound #{} pairs (partition 2 expanded)]
      (if-let [[s init] (first pairs)]
        (do (when-not (simple-symbol? s) (refuse! :destructuring form "a qualified local"))
            (let [init (cond (.containsKey own init) init
                             (and (symbol? init) (contains? bound init)) init
                             (generated-read? bound init) init
                             (seq-to-map? bound init) (let [g (seq-to-map? bound init)]
                                                        (list 'if (list 'clojure.core/seq? g) (with-meta '(throw nil) {:writ.lean.clj-model.translate/no-claim true}) g))
                             :else (refuse! :destructuring form
                                            (str "an expansion of clojure.core/destructure the model does not cover: "
                                                 (pr-str init))))]
              (recur (conj out s init) (conj bound s) (rest pairs))))
        out))))
