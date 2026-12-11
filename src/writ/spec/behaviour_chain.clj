(ns writ.spec.behaviour-chain
  "A behaviour spec's data chain and the frames of its steps, read from
  the code without running it.

  A step's frame, per outcome, is what it changes of the map it is
  given, on every return path tagged with that outcome: the keys it
  `assoc`s, `dissoc`s or `update`s, the paths it `assoc-in`s or
  `update-in`s, the keys a `merge` of a literal map writes, and, for a
  new map literal, the keys whose value is not the input's own and the
  keys of the input's shape it leaves out.  A path that passes on its
  input unchanged writes nothing.  A value writ cannot read this way
  (a new map where the input's shape is unknown, a value from a call)
  makes the frame the whole value, with why: `changes` is then left to
  its law.

  The keys a step reads are its input's: `(:k in)`, `(get in :k)`,
  `(get-in in [:k ..])`, and, of an input that is a vector, as a join
  passes on, `(:k (nth in i))`, [i :k], through destructuring, on any
  return path and in any test.  A read with a default, `(get in :k d)`, is not a need.

  Both are pure: the shapes they are read against, and what is wrong
  with the chain, are writ.spec.behaviour's."
  (:require [clojure.string :as str]
            [writ.spec.prop :as prop]
            [writ.spec.returns :as returns]))

(defn- head [f] (when (and (seq? f) (symbol? (first f))) (symbol (name (first f)))))

(defn input-form?
  "Is closed form v the input param itself, or a destructured map
  parameter's conversion of it: (if (seq? param) <as map> param)?"
  [param v]
  (or (= param v)
      (and (seq? v) (= 'if (first v)) (= 4 (count v)) (= param (nth v 3))
           (= (list 'clojure.core/seq? param) (second v)))))

;; --- the keys a step reads -------------------------------------------------------------

(defn- item-index
  "The index i when closed form x is item i of the input, (nth in i) or
  (nth in i d); else nil."
  [param x]
  (when (and (= 'nth (head x)) (<= 3 (count x) 4) (int? (nth x 2)) (input-form? param (second x)))
    (nth x 2)))

(defn- read-key
  "The key closed form f reads of the input, or nil: a keyword, or [i k],
  key k of the input's item i, where the input is a vector (what a join
  passes on)."
  [param f]
  (when (seq? f)
    (let [in? #(input-form? param %)
          of (fn [x] (cond (in? x) identity
                           (item-index param x) (let [i (item-index param x)] (fn [k] [i k]))))]
      (cond
        (and (keyword? (first f)) (= 2 (count f)) (of (second f))) ((of (second f)) (first f))
        (and (= 'get (head f)) (= 3 (count f)) (keyword? (nth f 2)) (of (second f))) ((of (second f)) (nth f 2))
        (and (= 'get-in (head f)) (= 3 (count f)) (vector? (nth f 2)) (keyword? (first (nth f 2)))
             (in? (second f)))
        (first (nth f 2))))))

(defn reads
  "{key path} of the keys of its input, param, that the return paths ps
  of a step read, each with the first path that reads it."
  [param ps]
  (reduce (fn [acc p]
            (reduce (fn [acc f]
                      (let [k (read-key param f)]
                        (if (and k (not (contains? acc k))) (assoc acc k p) acc)))
                    acc
                    (mapcat #(tree-seq coll? (fn [x] (if (map? x) (mapcat identity x) (seq x))) %)
                            (cons (:closed p) (:conds p)))))
          {} ps))

;; --- a step's frame ---------------------------------------------------------------------

(defn- path-of
  "A key, or a path of literal keys, as a frame names it: a path of one
  key is the key."
  [ks]
  (if (= 1 (count ks)) (first ks) (vec ks)))

(defn- own-value?
  "Is closed form x the input's own value at key k?"
  [param k x]
  (= k (read-key param x)))

(defn- whole [why] {:whole why})

(defn- lit-map? [m] (and (map? m) (every? keyword? (keys m))))

(def ^:private updates
  "Per fn that makes a new map from its first argument, the keys or
  paths a call of it, f, writes over that argument, given whether a form
  is the input's own value at a key (own?); nil where the call's other
  arguments are not ones writ reads."
  {'assoc (fn [f own?] (when (and (even? (count f)) (< 2 (count f)) (every? keyword? (take-nth 2 (drop 2 f))))
                         (for [[k x] (partition 2 (drop 2 f)) :when (not (own? k x))] k)))
   'dissoc (fn [f _] (when (and (< 1 (count f)) (every? keyword? (drop 2 f))) (drop 2 f)))
   'update (fn [f _] (when (and (<= 3 (count f)) (keyword? (nth f 2))) [(nth f 2)]))
   'assoc-in (fn [f _] (let [ks (when (<= 4 (count f)) (nth f 2))]
                         (when (and (vector? ks) (seq ks) (every? keyword? ks)) [(path-of ks)])))
   'merge (fn [f own?] (when (and (< 1 (count f)) (every? lit-map? (drop 2 f)))
                         (for [m (drop 2 f), [k x] m :when (not (own? k x))] k)))})

(defn- new-map-frame
  "The frame of map literal m, over an input of shape `shape`."
  [own? shape m]
  (if (map? shape)
    {:keys (into (set (for [[k x] m :when (not (own? k x))] k))
                 (for [[k t] shape :when (and (not (contains? m k)) (not (prop/opt-type? t)))] k))}
    (whole "it passes on a new map, and writ does not know the shape of what reaches the step")))

(defn frame-of
  "What closed form v, a value a step passes on, changes of the step's
  input, param, of shape `shape` (nil, unknown): {:keys #{k or [k ..]}},
  or {:whole why} where writ cannot tell which keys; `shown` is v as
  the source reads it, for why."
  ([param shape v] (frame-of param shape v v))
  ([param shape v shown]
   (let [own? #(own-value? param %1 %2)
         h (head v)
         h (if (= 'update-in h) 'assoc-in h)
         ks (when-let [u (get updates h)] (u v own?))]
     (cond
       (input-form? param v) {:keys #{}}
       ks (let [b (frame-of param shape (second v))] (if (:keys b) (update b :keys into ks) b))
       (lit-map? v) (new-map-frame own? shape v)
       :else (whole (str "writ cannot read what it changes of its input from " (pr-str shown)))))))

(defn join-frames
  "The frame of an edge whose paths' frames are fs: the keys any of them
  changes, or the first whole one."
  [fs]
  (or (first (filter :whole fs))
      {:keys (reduce into #{} (map :keys fs))}))

(defn- covered?
  "Does `changes` entry c let key or path w change: c is w, or a prefix
  of it?"
  [c w]
  (let [cv (if (vector? c) c [c])
        wv (if (vector? w) w [w])]
    (and (<= (count cv) (count wv)) (= cv (subvec wv 0 (count cv))))))

(defn outside
  "The keys or paths of frame keys ws that changes caps cs do not let
  change."
  [cs ws]
  (sort-by str (remove (fn [w] (some #(covered? % w) cs)) ws)))

(defn shown-keys [ks] (str/join ", " (map pr-str ks)))

(defn show-frame
  "Frame f as the plan says it."
  [f]
  (cond (:whole f) (str "the whole value: " (:whole f))
        (:unknown f) (str "not read: " (:unknown f))
        (empty? (:keys f)) "nothing: it passes on its input as it was"
        :else (shown-keys (sort-by str (:keys f)))))

(defn path-shown [p] (returns/show-path p))
