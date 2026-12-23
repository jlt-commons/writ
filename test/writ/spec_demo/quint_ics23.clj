(ns writ.spec-demo.quint-ics23
  "quint's examples/cosmos/ics23/ics23.qnt (Apache-2.0, Copyright 2022 Informal Systems,
  Igor Konnov): ICS-23 membership and non-membership proofs specialised to IAVL binary
  trees, modules basics, ics23 and the fns of module trees.

  A word (quint's List[int], a byte sequence) is a vector of ints, the empty word nil.
  Hashing is quint's: abstract, the word summed modulo 8 behind the header 32 0, so it
  returns ChildSize elements and collides freely; no cryptographic hash.  An exists proof
  is {:key :value :leaf {:prefix} :path [{:prefix :suffix} ..]}, a non-exists proof
  {:key :left :right}.")

;; --- module basics -----------------------------------------------------------------------

(defn nil-word?
  "isNil: the empty word is nil."
  [w]
  (zero? (count w)))

(defn- indices [w] (range (count w)))

(defn less-than?
  "lessThan, as the .qnt writes it: a proper prefix, or of equal length with some i where
  w1[i] < w2[i] and, for every j < i, w1[i] = w2[j] (not w1[j] = w2[j])."
  [w1 w2]
  (let [len1 (count w1) len2 (count w2)]
    (or (and (< len1 len2) (every? #(= (w1 %) (w2 %)) (indices w1)))
        (and (= len1 len2)
             (boolean (some (fn [i] (and (< (w1 i) (w2 i))
                                         (every? (fn [j] (or (not (< j i)) (= (w1 i) (w2 j)))) (indices w1))))
                            (indices w1)))))))

;; --- module ics23 ------------------------------------------------------------------------

(def min-prefix-len 1)
(def max-prefix-len 2)
(def child-size
  "ChildSize, with the length byte; it must exceed MaxPrefixLen."
  3)
(def empty-child [0 0 0])

(defn hash-word
  "hash: ChildSize elements, 32 at the head, the last the word's sum modulo 8."
  [w]
  [32 0 (mod (reduce + 0 w) 8)])

(defn slice
  "quint's l.slice(s, e): the items from s to before e."
  [w s e]
  (subvec w s e))

(defn exists-calculate
  "existsCalculate: the leaf's hash, then each inner node's, hashed upwards."
  [p]
  (let [k (:key p) v (:value p)
        leaf-hash (hash-word (-> (:prefix (:leaf p)) (conj (count k)) (into (hash-word k))
                                 (conj (count v)) (into (hash-word v))))]
    (reduce (fn [child inner] (hash-word (-> (:prefix inner) (into child) (into (:suffix inner)))))
            leaf-hash (:path p))))

(defn verify?
  "verify: the proof is of key and value, and calculates root."
  [proof root key value]
  (and (= key (:key proof)) (= value (:value proof)) (= root (exists-calculate proof))))

(defn verify-membership?
  "verifyMembership."
  [root proof key value]
  (verify? proof root key value))

(defn has-padding?
  "hasPadding."
  [inner min-p max-p suffix-len]
  (and (>= (count (:prefix inner)) min-p)
       (<= (count (:prefix inner)) max-p)
       (= suffix-len (count (:suffix inner)))))

(defn order-from-padding
  "orderFromPadding for IavlSpec: [branch ok]."
  [inner]
  (cond (has-padding? inner min-prefix-len max-prefix-len child-size) [0 true]
        (has-padding? inner (+ child-size min-prefix-len) (+ child-size max-prefix-len) 0) [1 true]
        :else [0 false]))

(defn left-branches-empty?
  "leftBranchesAreEmpty."
  [inner]
  (let [[o ok] (order-from-padding inner)
        pre (:prefix inner)]
    (and ok (not= 0 o)
         (>= (count pre) child-size)
         (let [from (- (count pre) child-size)]
           (= empty-child (slice pre from (+ from child-size)))))))

(defn left-most?
  "isLeftMost."
  [path]
  (every? #(or (has-padding? % min-prefix-len max-prefix-len child-size) (left-branches-empty? %)) path))

(defn right-branches-empty?
  "rightBranchesAreEmpty."
  [inner]
  (let [[o ok] (order-from-padding inner)]
    (and ok (not= 1 o)
         (= child-size (count (:suffix inner)))
         (= empty-child (:suffix inner)))))

(defn right-most?
  "isRightMost."
  [path]
  (every? #(or (has-padding? % (+ child-size min-prefix-len) (+ child-size max-prefix-len) 0)
               (right-branches-empty? %))
          path))

(defn left-step?
  "isLeftStep."
  [left right]
  (let [[lo lok] (order-from-padding left)
        [ro rok] (order-from-padding right)]
    (and lok rok (= ro (inc lo)))))

(defn left-neighbor?
  "isLeftNeighbor: some cut of the two paths, equidistant from the root, above which their
  nodes agree, at which left steps left of right, and below which left is right-most and
  right left-most."
  [lpath rpath]
  (boolean
   (some (fn [[li ri]]
           (and (= (- (count lpath) li) (- (count rpath) ri))
                (let [dist (- (count lpath) 1 li)]
                  (every? (fn [k] (let [l (lpath (+ li k)) r (rpath (+ ri k))]
                                    (and (= (:prefix l) (:prefix r)) (= (:suffix l) (:suffix r)))))
                          (range 1 (inc dist))))
                (left-step? (lpath li) (rpath ri))
                (right-most? (slice lpath 0 li))
                (left-most? (slice rpath 0 ri))))
         (for [li (indices lpath), ri (indices rpath)] [li ri]))))

(defn verify-non-membership?
  "verifyNonMembership, with the .qnt's check that the proof is of key."
  [root np key]
  (let [l (:left np) r (:right np)]
    (and (or (nil-word? (:key l)) (less-than? (:key l) key))
         (or (nil-word? (:key r)) (less-than? key (:key r)))
         (= key (:key np))
         (or (not (nil-word? (:key l))) (not (nil-word? (:key r))))
         (or (nil-word? (:key l)) (and (verify? l root (:key l) (:value l)) (less-than? (:key l) key)))
         (or (nil-word? (:key r)) (and (verify? r root (:key r) (:value r)) (less-than? key (:key r))))
         (cond (nil-word? (:key l)) (left-most? (:path r))
               (nil-word? (:key r)) (right-most? (:path l))
               :else (left-neighbor? (:path l) (:path r))))))

(def nil-proof {:key [] :value [] :leaf {:prefix []} :path []})
