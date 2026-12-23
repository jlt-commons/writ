(ns writ.spec-demo.quint-ics23
  "quint's examples/cosmos/ics23/ics23.qnt (Apache-2.0, Copyright 2022 Informal Systems,
  Igor Konnov): ICS-23 membership and non-membership proofs specialised to IAVL binary
  trees, modules basics, ics23 and the fns of module trees.

  A word (quint's List[int], a byte sequence) is a vector of ints, the empty word nil.
  Hashing is quint's: abstract, the word summed modulo 8 behind the header 32 0, so it
  returns ChildSize elements and collides freely; no cryptographic hash.  An exists proof
  is {:key :value :leaf {:prefix} :path [{:prefix :suffix} ..]}, a non-exists proof
  {:key :left :right}.  A tree is {:leafs {i {:key :value}} :left {i j} :right {i j}}, its
  nodes numbered 1 (the root) up, i's children 2i and 2i+1.")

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

(defn- slice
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

;; --- module ics23pbt ---------------------------------------------------------------------

(def pbt-byte
  "ics23pbt's Byte: 0..3 and 32, for hash headers."
  (conj (set (range 4)) 32))

(defn to-word
  "toWord: map m's values in the order of its keys."
  [m]
  (mapv m (sort (keys m))))

(defn extend-proof
  "extend: the proof's path with one more node, of word: \"turnLeft\" puts it all in the
  prefix, else the prefix takes MaxPrefixLen of it and the suffix the next ChildSize."
  [proof dir word]
  (let [node (if (= "turnLeft" dir)
               {:prefix word :suffix []}
               {:prefix (slice word 0 max-prefix-len) :suffix (slice word max-prefix-len (+ max-prefix-len child-size))})]
    (update proof :path conj node)))

;; --- module trees ------------------------------------------------------------------------

(def tree-byte
  "trees' Byte: 0..7 and 32."
  (conj (set (range 8)) 32))

(def height 3)

(defn- pow2 [h] (bit-shift-left 1 h))

(defn node-parents
  "parents: i's ancestors, from its binary digits."
  [i]
  (disj (set (map #(quot i (pow2 %)) (range 1 (inc height)))) 0))

(defn node?
  "isNode."
  [t k]
  (or (= 1 k) (contains? (:leafs t) k) (contains? (:left t) k) (contains? (:right t) k)))

(defn compute-hashes
  "computeHashes: every node's hash, children before parents (from 2^height down to 1), a
  leaf as existsCalculate hashes it with prefix [0], an inner node [0] and its children's
  hashes, EmptyChild for one it lacks."
  [t]
  (let [put (fn [hm k]
              (assoc hm k
                     (if-let [leaf (get (:leafs t) k)]
                       (hash-word (-> [0] (conj (count (:key leaf))) (into (hash-word (:key leaf)))
                                      (conj (count (:value leaf))) (into (hash-word (:value leaf)))))
                       (let [or-empty (fn [cm] (if (contains? cm k) (get hm (get cm k)) empty-child))]
                         (hash-word (-> [0] (into (or-empty (:left t))) (into (or-empty (:right t)))))))))
        max-node (pow2 height)]
    (reduce (fn [m k] (if (node? t (- max-node k)) (put m (- max-node k)) m)) {} (range (pow2 height)))))

(defn leaf-keys
  "Init's leafKeys: those of idx no other's ancestor."
  [idx]
  (set (filter (fn [i] (every? #(not (contains? (node-parents %) i)) idx)) idx)))

(defn tree-of
  "Init's tree: the leaves of idx, valued by vs ({leaf value}), and their ancestors."
  [idx vs]
  (let [ls (leaf-keys idx)
        all-parents (set (mapcat node-parents ls))
        nodes (into all-parents ls)
        lefts (filter #(contains? nodes (* 2 %)) all-parents)
        rights (filter #(contains? nodes (inc (* 2 %))) all-parents)]
    {:leafs (into {} (for [k ls] [k {:key [k] :value [(get vs k)]}]))
     :left (into {} (for [i lefts] [i (* 2 i)]))
     :right (into {} (for [i rights] [i (inc (* 2 i))]))}))

(defn leaf->exists-proof
  "leafToExistsProof over tree t and its node hashes: each height h from 1 the key is at
  least 2^h, an inner node at parent key / 2^h, which goes left when key = 2 * parent (the
  .qnt compares the leaf's key, not the child's on the path)."
  [t node-hashes key]
  (let [path (reduce (fn [p h]
                       (if (< key (pow2 h))
                         p
                         (let [parent (quot key (pow2 h))
                               or-child (fn [cm] (if (contains? cm parent) (get node-hashes (get cm parent)) empty-child))]
                           (if (= key (* 2 parent))
                             (conj p {:prefix [0] :suffix (or-child (:right t))})
                             (conj p {:prefix (into [0] (or-child (:left t))) :suffix []})))))
                     [] (range 1 (inc height)))]
    {:key [key] :value (get-in t [:leafs key :value]) :leaf {:prefix [0]} :path path}))

(defn tree?
  "isTree: t is an ordered binary tree from 1."
  [t]
  (let [lk (set (keys (:leafs t))) lf (:left t) rt (:right t)
        all (into lk (concat (keys lf) (keys rt)))]
    (and (empty? (filter #(contains? lf %) lk))
         (empty? (filter #(contains? rt %) lk))
         (contains? all 1)
         (every? (fn [[k v]] (> v k)) lf)
         (every? (fn [[k v]] (> v k)) rt)
         (every? #(or (not (contains? rt %)) (< (lf %) (rt %))) (keys lf))
         (every? (fn [[a b]] (or (not (< a b)) (less-than? (get-in t [:leafs a :key]) (get-in t [:leafs b :key]))))
                 (for [a lk b lk] [a b]))
         (every? #(or (= 1 %) (some (fn [[_ v]] (= v %)) lf) (some (fn [[_ v]] (= v %)) rt)) all))))

(defn- init
  "Before module trees' or ics23pbt's Init has drawn: {}."
  [_]
  [:ready {}])
