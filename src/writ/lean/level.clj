(ns writ.lean.level
  "The universe-level API the meta layer is written against: Ansatz's
  ansatz.kernel.level over writ.kernel.level, with the meta layer's level
  comparison (simplify, and level<= by Lean's Level.geq), which the kernel
  does not use.

  Ported from Ansatz's src/ansatz/kernel/level.clj and
  src-java/ansatz/kernel/Level.java (Apache 2.0).  See NOTICE."
  (:require [writ.kernel.level :as l]))

(def zero l/zero)
(defn succ [x] (l/succ x))
(defn level-max [a b] (l/max a b))
(defn imax [a b] (l/imax a b))
(defn param [nm] (l/param nm))
(defn mvar "A universe metavariable: meta layer only, never admitted by the kernel." [id] (l/mvar (long id)))

(def ^:private tag-kws [:zero :succ :max :imax :param :mvar])
(defn tag [x] (nth tag-kws (l/tag x)))

(defn level-zero? [x] (== l/ZERO (l/tag x)))
(defn succ? [x] (== l/SUCC (l/tag x)))
(defn max? [x] (== l/MAX (l/tag x)))
(defn imax? [x] (== l/IMAX (l/tag x)))
(defn param? [x] (== l/PARAM (l/tag x)))
(defn mvar? [x] (== l/MVAR (l/tag x)))
(defn mvar-id ^long [x] (l/mvar-id x))
(defn has-mvar? [x] (l/has-mvar? x))
(defn has-param? [x] (l/has-param? x))

(defn occurs?
  "Does the universe metavariable id occur in x?  (Lean LevelDefEq.lean's
  occurs check.)"
  [id x]
  (case (int (l/tag x))
    5 (== (long id) (l/mvar-id x))
    1 (occurs? id (l/pred x))
    (2 3) (or (occurs? id (l/lhs x)) (occurs? id (l/rhs x)))
    false))

(defn succ-pred [x] (l/pred x))
(defn max-lhs [x] (l/lhs x))
(defn max-rhs [x] (l/rhs x))
(defn imax-lhs [x] (l/lhs x))
(defn imax-rhs [x] (l/rhs x))
(defn param-name [x] (l/param-name x))

(defn is-never-zero? [x] (l/never-zero? x))
(defn to-nat "The number x denotes, or nil when it holds a parameter." [x]
  (let [k (l/to-nat x)] (when (>= k 0) k)))
(defn from-nat [k] (l/from-nat (long k)))
(defn instantiate [x subst] (l/instantiate x subst))

;; --- simplify: Level.java's simplify ---------------------------------------------------

(defn- offset [x] (loop [x x k 0] (if (succ? x) (recur (l/pred x) (inc k)) [x k])))
(defn- explicit? [x] (level-zero? (first (offset x))))
(defn- max-components [x] (if (max? x) (concat (max-components (l/lhs x)) (max-components (l/rhs x))) [x]))

(defn- norm-compare
  "Lean's is_norm_lt as a comparator: by kind of base, then the base, then
  the offset."
  [a b]
  (let [[ba oa] (offset a), [bb ob] (offset b)]
    (if (not= ba bb)
      (cond (not= (l/tag ba) (l/tag bb)) (compare (l/tag ba) (l/tag bb))
            (param? ba) (compare (str (l/param-name ba)) (str (l/param-name bb)))
            (mvar? ba) (compare (l/mvar-id ba) (l/mvar-id bb))
            :else (compare (hash ba) (hash bb)))
      (compare oa ob))))

(declare simplify)

(defn- simplify-max [x]
  (let [comps (vec (sort norm-compare (mapcat max-components (map simplify (max-components x)))))
        n (count comps)
        [result idx]
        (if (and (pos? n) (explicit? (comps 0)))
          (let [idx (loop [i 0] (if (and (< (inc i) n) (explicit? (comps (inc i)))) (recur (inc i)) i))
                ek (second (offset (comps idx)))
                subsumed? (some #(>= (second (offset (comps %))) ek) (range (inc idx) n))]
            [(if subsumed? [] [(comps idx)]) (inc idx)])
          [[] 0])
        result (if (< idx n)
                 (loop [i (inc idx), out (conj result (comps idx)), [pb po] (offset (comps idx))]
                   (if (>= i n)
                     out
                     (let [[cb co] (offset (comps i))]
                       (if (= pb cb)
                         (if (> co po)
                           (recur (inc i) (assoc out (dec (count out)) (comps i)) [pb co])
                           (recur (inc i) out [pb po]))
                         (recur (inc i) (conj out (comps i)) [cb co])))))
                 result)]
    (if (empty? result)
      l/zero
      (reduce (fn [r c] (l/max-raw c r)) (peek result) (rest (rseq result))))))

(defn simplify
  "A normal form for x: offsets pushed through max, max arguments
  flattened, sorted and deduplicated, explicit levels subsumed."
  [x]
  (case (int (l/tag x))
    0 l/zero
    1 (let [inner (simplify (l/pred x))]
        (if (max? inner)
          (simplify (l/max-raw (l/succ (l/lhs inner)) (l/succ (l/rhs inner))))
          (l/succ inner)))
    2 (simplify-max x)
    3 (let [a (simplify (l/lhs x)), b (simplify (l/rhs x))]
        (cond (level-zero? b) l/zero
              (l/never-zero? b) (simplify (l/max-raw a b))
              (= a b) a
              (= 1 (l/to-nat a)) b
              :else (l/imax a b)))
    x))

;; --- comparison: Level.java's geq, after Lean's Level.geq --------------------------------

(declare geq-go)

(defn- geq-fallback [u v]
  (if (imax? v)
    (and (geq-go u (l/lhs v)) (geq-go u (l/rhs v)))
    (let [[bu ou] (offset u), [bv ov] (offset v)]
      (cond (or (= bu bv) (level-zero? bv)) (>= ou ov)
            (and (== ou ov) (pos? ou)) (geq-go bu bv)
            :else false))))

(defn- geq-go [u v]
  (cond (= u v) true
        (level-zero? v) true
        (max? v) (and (geq-go u (l/lhs v)) (geq-go u (l/rhs v)))
        (max? u) (or (geq-go (l/lhs u) v) (geq-go (l/rhs u) v) (geq-fallback u v))
        (imax? u) (geq-go (l/rhs u) v)
        (and (succ? u) (succ? v)) (geq-go (l/pred u) (l/pred v))
        :else (geq-fallback u v)))

(defn level-leq "a <= b for every assignment of the parameters." [a b]
  (geq-go (simplify b) (simplify a)))
(def level<= level-leq)

(defn level=
  "Definitional equality of levels: equal, equal once simplified, or each
  <= the other."
  [a b]
  (or (identical? a b) (= a b)
      (let [sa (simplify a), sb (simplify b)]
        (or (= sa sb) (and (level-leq sa sb) (level-leq sb sa))))))

(defn ->string
  "A level as Ansatz's Level.toString displays it: numerals, (l + n), (max a b),
  (imax a b), the parameter's name, ?lmN."
  [x]
  (cond
    (level-zero? x) "0"
    (succ? x) (loop [b x n 0]
                (if (succ? b)
                  (recur (succ-pred b) (inc n))
                  (if (level-zero? b) (str n) (str "(" (->string b) " + " n ")"))))
    (max? x) (str "(max " (->string (max-lhs x)) " " (->string (max-rhs x)) ")")
    (imax? x) (str "(imax " (->string (imax-lhs x)) " " (->string (imax-rhs x)) ")")
    (param? x) (str (param-name x))
    (mvar? x) (str "?lm" (mvar-id x))
    :else "?level"))
