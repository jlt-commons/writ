(ns writ.spec.model-states
  "The reachable set R of a model check as its certificate's laws read it
  (writ.spec.model-check).

  R at a position is one value, a vector of blocks of at most :chunk states each, held by a
  var of its own (`shared`), so every law of the certificate reads the same R by name.  The
  var is marked `:writ.lean.clj-model.literal/shared`, and writ's model of the law defines
  its value once as a kernel constant (writ.lean.clj-model.literal) where a quoted literal
  would be written into each law.

  A state of R is as membership compares it: its value, or [value vars] where the spec has
  vars.  The laws read R three ways:

    `scan`       x is a state of some block of R
    `witness`    x is the state of R at one of the [block index] pairs js__m binds: the
                 successors the search found, which says no more than `scan` (a state equal
                 to one of R's is in R), and costs a lookup where `scan` walks R
    `block-form` the states of block i of R, each [value var .. js], its vars in the order
                 the spec declares them and js its hints, every state of the block
                 (`range` of its `count`); with `count-form`, R has nb blocks, so the laws for
                 blocks 0 .. nb-1 together range over all of R, and the kernel checks both")

(def ^:private states-ns 'writ.spec.model-states.r)

(defn blocks
  "xs in blocks of at most n, as a vector of vectors."
  [n xs]
  (mapv vec (partition-all n xs)))

(def ^:private interned
  ;; [[value sym] ..]: the var of each value R took, by identity, so a value searched once
  ;; is interned once however many times its certificate is stated
  (atom []))

(defn shared
  "The qualified symbol of a var holding value v, marked shared; one var per value (by
  identity), never rebound."
  [v]
  (or (some (fn [[x s]] (when (identical? x v) s)) @interned)
      (locking interned
        (let [ns (create-ns states-ns)
              sym (symbol (str "r" (count @interned)))]
          (intern ns (with-meta sym {:writ.lean.clj-model.literal/shared true}) v)
          (let [q (symbol (str states-ns) (str sym))]
            (swap! interned conj [v q])
            q)))))

(defn same?
  "Clojure's `=` of two states: writ's model of it (writ.lean.clj-model.translate) answers
  true at once when the two are the same term, and compares them as `=` does otherwise
  (CljM.eqS)."
  [x y]
  (= x y))

(defn scan
  "The test that x is one of R's states, R the symbol of its var.  Plain `=`: the laws with
  binders that read it (the init law, the first step's) are proved by writ's prover, which
  reads `=` and not `same?`."
  [R x]
  (list 'clojure.core/some
        (list 'clojure.core/fn '[b__m] (list 'clojure.core/some (list 'clojure.core/fn '[r__m] (list 'clojure.core/= 'r__m x)) 'b__m))
        R))

(defn witness
  "The test that x is R's state at one of the [block index] pairs js__m binds."
  [R x]
  (list 'clojure.core/some
        (list 'clojure.core/fn '[[b__m k__m]]
              (list 'writ.spec.model-states/same? x (list 'clojure.core/nth (list 'clojure.core/nth R 'b__m) 'k__m)))
        'js__m))

(defn block-form
  "The states of block i of R as a law ranges over them: [value var .. js] each, `kws` the
  vars' keys in the order the spec declares them (nil: a state is its value), `hints` the
  js of each state of the block in order."
  [R i kws hints]
  (let [r 'r__m
        state (if (seq kws)
                (into [(list 'clojure.core/nth r 0)] (map (fn [k] (list 'clojure.core/get (list 'clojure.core/nth r 1) k)) kws))
                [r])]
    (list 'clojure.core/map
          (list 'clojure.core/fn '[k__m]
                (list 'clojure.core/let [r (list 'clojure.core/nth (list 'clojure.core/nth R i) 'k__m)]
                      (conj state (list 'clojure.core/nth (list 'quote (vec hints)) 'k__m))))
          (list 'clojure.core/range (list 'clojure.core/count (list 'clojure.core/nth R i))))))

(defn count-form
  "The test that R has nb blocks."
  [R nb]
  (list 'clojure.core/= nb (list 'clojure.core/count R)))

(defn covers?
  "Do the laws (each with :block) range over every block of an R of nb blocks, each once?"
  [laws nb]
  (= (range nb) (sort (keep :block laws))))
