(ns writ.kernel.level
  "Universe levels: zero, succ, max, imax, parameters and metavariables.
  Only what the kernel uses: construction with Lean's local
  simplifications (mk_max, mk_imax), instantiation, and equivalence and >=
  on normal forms.  A metavariable is the meta layer's hole: the kernel
  never admits a declaration holding one, and to these functions it is an
  atom like a parameter.

  Ported from Ansatz's kernel (src-java/ansatz/kernel/Level.java,
  Apache 2.0), itself a reimplementation of Lean 4's kernel level.cpp
  (Apache 2.0, Microsoft Corporation).  See NOTICE."
  (:refer-clojure :exclude [max])
  (:require [writ.kernel.name :as n]))

(set! *warn-on-reflection* true)

;; tags
(def ^:const ZERO 0)
(def ^:const SUCC 1)
(def ^:const MAX 2)
(def ^:const IMAX 3)
(def ^:const PARAM 4)
(def ^:const MVAR 5)

(deftype Level [^long tag ^long hash o0 o1 has-param has-mvar]
  Object
  (equals [this o]
    (or (identical? this o)
        (and (instance? Level o)
             (let [^Level o o]
               (and (== tag (.-tag o)) (== hash (.-hash o))
                    (= o0 (.-o0 o)) (= o1 (.-o1 o)))))))
  (hashCode [_] hash)
  (toString [_]
    (case tag
      0 "0"
      1 (str "(succ " o0 ")")
      2 (str "(max " o0 " " o1 ")")
      3 (str "(imax " o0 " " o1 ")")
      4 (str o0)
      5 (str "?u" o0))))

(defn tag ^long [^Level l] (.-tag l))
(defn pred [^Level l] (.-o0 l))
(defn lhs [^Level l] (.-o0 l))
(defn rhs [^Level l] (.-o1 l))
(defn param-name [^Level l] (.-o0 l))
(defn has-param? [^Level l] (.-has-param l))
(defn has-mvar? [^Level l] (.-has-mvar l))
(defn mvar-id ^long [^Level l] (.-o0 l))

(defn- mix ^long [^long a ^long b ^long t]
  (unchecked-add-int (unchecked-multiply-int (unchecked-add-int (unchecked-multiply-int a 31) b) 31) t))

(def zero (Level. ZERO 7 nil nil false false))

(defn succ [^Level l]
  (Level. SUCC (unchecked-add-int (unchecked-multiply-int (.-hash l) 31) SUCC) l nil (.-has-param l)
          (.-has-mvar l)))

(defn max-raw [^Level a ^Level b]
  (Level. MAX (mix (.-hash a) (.-hash b) MAX) a b (or (.-has-param a) (.-has-param b))
          (or (.-has-mvar a) (.-has-mvar b))))

(defn imax-raw [^Level a ^Level b]
  (Level. IMAX (mix (.-hash a) (.-hash b) IMAX) a b (or (.-has-param a) (.-has-param b))
          (or (.-has-mvar a) (.-has-mvar b))))

(defn param [nm]
  (Level. PARAM (unchecked-add-int (unchecked-multiply-int (hash nm) 31) PARAM) nm nil true false))

(defn mvar
  "The universe metavariable with id id (a long)."
  [^long id]
  (Level. MVAR (unchecked-add-int (unchecked-multiply-int (hash id) 31) MVAR) id nil false true))

(defn from-nat [k] (nth (iterate succ zero) k))

(defn- offset
  "[base k] of l = succ^k(base)."
  [l]
  (loop [l l, k 0] (if (== SUCC (tag l)) (recur (pred l) (inc k)) [l k])))

(defn- explicit-depth
  "k for succ^k(0), else -1."
  ^long [l]
  (let [[b k] (offset l)] (if (== ZERO (tag b)) k -1)))

(defn- explicit? [l] (>= (explicit-depth l) 0))

(defn never-zero? [l]
  (case (int (tag l))
    1 true
    2 (or (never-zero? (lhs l)) (never-zero? (rhs l)))
    3 (never-zero? (rhs l))
    false))

(defn max
  "Lean's mk_max: only its local simplifications."
  [l1 l2]
  (let [n1 (explicit-depth l1), n2 (explicit-depth l2)]
    (cond
      (and (>= n1 0) (>= n2 0)) (if (>= n1 n2) l1 l2)
      (= l1 l2) l1
      (== ZERO (tag l1)) l2
      (== ZERO (tag l2)) l1
      (and (== MAX (tag l2)) (or (= (lhs l2) l1) (= (rhs l2) l1))) l2
      (and (== MAX (tag l1)) (or (= (lhs l1) l2) (= (rhs l1) l2))) l1
      :else (let [[b1 o1] (offset l1), [b2 o2] (offset l2)]
              (if (= b1 b2)
                (if (> o1 o2) l1 l2)
                (max-raw l1 l2))))))

(defn imax
  "Lean's mk_imax."
  [l1 l2]
  (cond
    (never-zero? l2) (max l1 l2)
    (== ZERO (tag l2)) l2
    (== ZERO (tag l1)) l2
    (= l1 (from-nat 1)) l2
    (= l1 l2) l1
    :else (imax-raw l1 l2)))

(defn to-nat
  "The number a level without parameters denotes, else -1."
  ^long [l]
  (case (int (tag l))
    0 0
    1 (let [k (to-nat (pred l))] (if (>= k 0) (inc k) -1))
    2 (let [a (to-nat (lhs l)), b (to-nat (rhs l))] (if (and (>= a 0) (>= b 0)) (clojure.core/max a b) -1))
    3 (let [a (to-nat (lhs l)), b (to-nat (rhs l))]
        (if (and (>= a 0) (>= b 0)) (if (zero? b) 0 (clojure.core/max a b)) -1))
    -1))

(defn instantiate
  "l with each parameter in subst ({name level}) replaced."
  [l subst]
  (case (int (tag l))
    0 zero
    1 (let [p (instantiate (pred l) subst)] (if (identical? p (pred l)) l (succ p)))
    2 (let [a (instantiate (lhs l) subst), b (instantiate (rhs l) subst)]
        (if (and (identical? a (lhs l)) (identical? b (rhs l))) l (max a b)))
    3 (let [a (instantiate (lhs l) subst), b (instantiate (rhs l) subst)]
        (if (and (identical? a (lhs l)) (identical? b (rhs l))) l (imax a b)))
    4 (get subst (param-name l) l)
    5 l))

(defn normalizes-to-zero?
  "Lean's normalizes_to_zero: zero for every assignment, read syntactically."
  [l]
  (case (int (tag l))
    0 true
    2 (and (normalizes-to-zero? (lhs l)) (normalizes-to-zero? (rhs l)))
    3 (normalizes-to-zero? (rhs l))
    false))

(defn- max-args [l]
  (if (== MAX (tag l)) (concat (max-args (lhs l)) (max-args (rhs l))) [l]))

(defn- norm-compare
  "Lean's is_norm_lt as a comparator: by base (kind, then content), then offset."
  [a b]
  (if (identical? a b)
    0
    (let [[la ka] (offset a), [lb kb] (offset b)]
      (if (not= la lb)
        (if (not= (tag la) (tag lb))
          (compare (tag la) (tag lb))
          (case (int (tag la))
            4 (let [x (param-name la), y (param-name lb)]
                (if (and (instance? writ.kernel.name.Name x) (instance? writ.kernel.name.Name y))
                  (n/compare-names x y)
                  (compare (str x) (str y))))
            5 (compare (mvar-id la) (mvar-id lb))
            (2 3) (if (not= (lhs la) (lhs lb)) (norm-compare (lhs la) (lhs lb)) (norm-compare (rhs la) (rhs lb)))
            0))
        (compare ka kb)))))

(defn- succ-n [l k] (nth (iterate succ l) k))

(defn normalize
  "Lean's normalize: offsets pushed inward, max arguments flattened,
  sorted and deduplicated."
  [l]
  (let [[r k] (offset l)]
    (case (int (tag r))
      3 (succ-n (imax (normalize (lhs r)) (normalize (rhs r))) k)
      2 (let [args (vec (sort norm-compare (mapcat (comp max-args normalize) (max-args r))))
              i (if (explicit? (args 0))
                  (let [i (loop [i 0] (if (and (< (inc i) (count args)) (explicit? (args (inc i)))) (recur (inc i)) i))
                        ek (second (offset (args i)))
                        j (loop [j (inc i)] (if (and (< j (count args)) (< (second (offset (args j))) ek)) (recur (inc j)) j))]
                    ;; the explicit universe is subsumed by succ^k'(l), k' >= k
                    (if (< j (count args)) (inc i) i))
                  0)
              ;; first is bound before the loop: loop bindings are sequential, and
              ;; [(args i)] inside it would read the rebound i
              first-arg (args i)
              rargs (loop [i (inc i), rargs [first-arg], [prev pk] (offset first-arg)]
                      (if (>= i (count args))
                        rargs
                        (let [[curr ck] (offset (args i))]
                          (if (= prev curr)
                            (if (< pk ck)
                              (recur (inc i) (assoc rargs (dec (count rargs)) (args i)) [prev ck])
                              (recur (inc i) rargs [prev pk]))
                            (recur (inc i) (conj rargs (args i)) [curr ck])))))]
          (reduce (fn [out a] (max (succ-n a k) out))
                  (succ-n (peek rargs) k)
                  (rest (rseq rargs))))
      l)))

(defn equivalent?
  "Lean's is_equivalent: equal, or equal once normalised."
  [a b]
  (or (= a b) (= (normalize a) (normalize b))))

(declare geq?)

(defn- geq-core? [l1 l2]
  (cond
    (or (= l1 l2) (== ZERO (tag l2))) true
    (== MAX (tag l2)) (and (geq? l1 (lhs l2)) (geq? l1 (rhs l2)))
    (and (== MAX (tag l1)) (or (geq? (lhs l1) l2) (geq? (rhs l1) l2))) true
    (== IMAX (tag l2)) (and (geq? l1 (lhs l2)) (geq? l1 (rhs l2)))
    (== IMAX (tag l1)) (geq? (rhs l1) l2)
    :else (let [[b1 k1] (offset l1), [b2 k2] (offset l2)]
            (cond (or (= b1 b2) (== ZERO (tag b2))) (>= k1 k2)
                  (and (== k1 k2) (pos? k1)) (geq? b1 b2)
                  :else false))))

(defn geq?
  "Lean's is_geq: a >= b for every assignment, decided on normal forms."
  [a b]
  (geq-core? (normalize a) (normalize b)))
