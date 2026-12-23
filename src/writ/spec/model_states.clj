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
                 to one of R's is in R), and costs a lookup where `scan` walks R; past
                 `wide` successors of a state, a lookup in the set of them
                 (`witness-in-set`)
    `block-form` the states of block i of R, each [value var .. js], its vars in the order
                 the spec declares them and js its hints, every state of the block
                 (`range` of its `count`); with `count-form`, R has nb blocks, so the laws for
                 blocks 0 .. nb-1 together range over all of R, and the kernel checks both

  A transition's laws differ only in the block: its obligation is one fn of [nb i]
  (`obligation`), defined once (`define!`) with its source for writ's model, so the kernel
  translates it once and each law is a call of it, `(o nb i)`."
  (:require [writ.hash :as hash]))

(def ^:private states-ns 'writ.spec.model-states.r)

(def ^:private obligations-ns 'writ.spec.model-states.ob)

(defn blocks
  "xs in blocks of at most n, as a vector of vectors."
  [n xs]
  (mapv vec (partition-all n xs)))

(def ^:private interned
  ;; [[value sym] ..]: the var of the values R took lately, by identity, so a value searched
  ;; once is printed and hashed once however many times its certificate is stated
  (atom ()))

(defn shared
  "The qualified symbol of a var holding value v, marked shared: named by the sha256 of v's
  text, so a check states the same law whatever ran before it in the process (a bundle's
  verify states it again), and equal values share it."
  [v]
  (or (some (fn [[x s]] (when (identical? x v) s)) @interned)
      (locking interned
        (let [ns (create-ns states-ns)
              sym (symbol (str "r" (subs (hash/sha256 (hash/pr-full v)) 0 16)))
              q (symbol (str states-ns) (str sym))]
          (when-not (= v (some-> (get (ns-interns ns) sym) deref))
            (intern ns (with-meta sym {:writ.lean.clj-model.literal/shared true}) v))
          (swap! interned #(take 32 (cons [v q] %)))
          q))))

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

(def wide
  "Past this many successors of a state, a transition's laws look its successors up in a
  set (`witness-in-set`) rather than scan its hints for each (`witness`)."
  16)

(defn witness-in-set
  "`witness` for a wide transition: x is in the set of R's states at the pairs js__m binds,
  `witness-binding`'s, made once per state of the law's domain, so a state with n
  successors costs n lookups where a scan of js__m for each costs n² (writ-c7d.149).  It
  says what `witness` says: a hash set's membership is Clojure's `=`, and writ's model reads
  `contains?` as CljM's `=`.  The kernel's reduction of it is no cheaper (CljM's sets are
  lists, a set is built by n insertions), so a narrow transition keeps the scan."
  [x]
  (list 'clojure.core/contains? 'ws__m x))

(defn witness-binding
  "The binding of the set `witness-in-set` reads, the states of R at the pairs js__m binds."
  [R]
  ['ws__m (list 'clojure.core/into #{}
                (list 'clojure.core/map
                      (list 'clojure.core/fn '[[b__m k__m]] (list 'clojure.core/nth (list 'clojure.core/nth R 'b__m) 'k__m))
                      'js__m))])

(defn block-form
  "The states of block i of R as a law ranges over them: [value var .. js] each, `kws` the
  vars' keys in the order the spec declares them (nil: a state is its value), H the symbol
  of the var holding each block's hints, the js of each of its states in order.  i is a
  form: the block's index, or the parameter of the transition's `obligation`."
  [R i kws H]
  (let [r 'r__m
        state (if (seq kws)
                (into [(list 'clojure.core/nth r 0)] (map (fn [k] (list 'clojure.core/get (list 'clojure.core/nth r 1) k)) kws))
                [r])]
    (list 'clojure.core/map
          (list 'clojure.core/fn '[k__m]
                (list 'clojure.core/let [r (list 'clojure.core/nth (list 'clojure.core/nth R i) 'k__m)]
                      (conj state (list 'clojure.core/nth (list 'clojure.core/nth H i) 'k__m))))
          (list 'clojure.core/range (list 'clojure.core/count (list 'clojure.core/nth R i))))))

(defn count-form
  "The test that R has nb blocks."
  [R nb]
  (list 'clojure.core/= nb (list 'clojure.core/count R)))

(defn covers?
  "Do the laws (each with :block) range over every block of an R of nb blocks, each once?"
  [laws nb]
  (= (range nb) (sort (keep :block laws))))

(defn obligation
  "The obligation of a transition over the blocks of R, as one fn of [n__m i__m]: R has n__m
  blocks, and body (over block i__m, read by `block-form` with i__m) holds.  {:sym :form}:
  form the fn, sym the symbol of the var `define!` defines it as, named by the fn's text and
  the spec's namespace spec-ns, so the same obligation is the same var."
  [spec-ns R body]
  (let [form (list 'fn '[n__m i__m] (list 'and (list 'clojure.core/= 'n__m (list 'clojure.core/count R)) body))]
    {:form form
     :sym (symbol (str obligations-ns) (str "o" (subs (hash/sha256 (hash/pr-full [spec-ns form])) 0 16)))}))

(defn define!
  "Define var sym (of `obligation`) as the fn (make) gives, whose source, read in spec-ns,
  is form: the form the check runs (qualified), which writ's model translates
  (writ.lean.clj-model.callees reads it off the var).  Defined again only when the source
  differs."
  [sym form spec-ns make]
  (let [src {:form form :ns spec-ns}
        ns (create-ns (symbol (namespace sym)))
        v (get (ns-interns ns) (symbol (name sym)))]
    (when-not (and v (= src (:writ.lean.clj-model.callees/source (meta v))))
      (intern ns
              (with-meta (symbol (name sym)) {:writ.lean.clj-model.callees/source src})
              (make)))
    sym))

(defn shared-by-value
  "As `shared`: a small value, a transition's hints, built anew each time the certificate is
  stated, takes the var of an equal one, named by its text."
  [v]
  (shared v))
