(ns writ.spec-demo.quint-ics23-trees
  "quint's examples/cosmos/ics23/ics23.qnt (Apache-2.0, Copyright 2022 Informal Systems),
  module trees: random sorted binary trees of height 3 to test ICS-23's proofs on.  A tree
  is {:leafs {i {:key :value}} :left {i j} :right {i j}}, its nodes numbered 1 (the root)
  up, i's children 2i and 2i+1."
  (:require [writ.spec-demo.quint-ics23 :as q]))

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
                       (q/hash-word (-> [0] (conj (count (:key leaf))) (into (q/hash-word (:key leaf)))
                                      (conj (count (:value leaf))) (into (q/hash-word (:value leaf)))))
                       (let [or-empty (fn [cm] (if (contains? cm k) (get hm (get cm k)) q/empty-child))]
                         (q/hash-word (-> [0] (into (or-empty (:left t))) (into (or-empty (:right t)))))))))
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
                               or-child (fn [cm] (if (contains? cm parent) (get node-hashes (get cm parent)) q/empty-child))]
                           (if (= key (* 2 parent))
                             (conj p {:prefix [0] :suffix (or-child (:right t))})
                             (conj p {:prefix (into [0] (or-child (:left t))) :suffix []})))))
                     [] (range 1 (inc height)))]
    {:key [key] :value (get-in t [:leafs key :value]) :leaf {:prefix [0]} :path path}))

;; trees' state, once Init has drawn: {:tree t :node-hashes (compute-hashes t)}; leftKey,
;; rightKey and inputKey are the predicates' arguments.

(defn init-tree
  "Init's tree and its hashes, from nodes idx valued by vs."
  [idx vs]
  (let [t (tree-of idx vs)] {:tree t :node-hashes (compute-hashes t)}))

(defn- leaf-key-set [s] (set (keys (get-in s [:tree :leafs]))))

(defn- proof-of [s k] (leaf->exists-proof (:tree s) (:node-hashes s) k))

(defn tree-proof-inv?
  "TreeProofInv at leftKey l and rightKey r: their proofs calculate one root."
  [s l r]
  (or (not (and (contains? (leaf-key-set s) l) (contains? (leaf-key-set s) r)))
      (= (q/exists-calculate (proof-of s l)) (q/exists-calculate (proof-of s r)))))

(defn mem-inv?
  "MemInv at inputKey i."
  [s i]
  (or (not (contains? (leaf-key-set s) i))
      (let [proof (proof-of s i)]
        (q/verify-membership? (q/exists-calculate proof) proof [i] (:value proof)))))

(defn- non-mem-verified? [root lproof rproof i]
  (q/verify-non-membership? root {:key [i] :left lproof :right rproof} [i]))

(defn- member-should-falsify?
  "MemberShouldFalsify."
  [s i lproof rproof]
  (and (contains? (leaf-key-set s) i)
       (not (non-mem-verified? (q/exists-calculate lproof) lproof rproof i))))

(defn- non-member-in-the-middle?
  "NonMemberInTheMiddle."
  [s l r i lproof rproof]
  (and (not (contains? (leaf-key-set s) i))
       (= (and (every? #(or (<= % l) (>= % r)) (leaf-key-set s)) (< l i) (< i r))
          (non-mem-verified? (q/exists-calculate lproof) lproof rproof i))))

(defn- non-member-left?
  "NonMemberLeft."
  [s r i lproof rproof]
  (and (q/nil-word? (:key lproof))
       (= (and (every? #(<= r %) (leaf-key-set s)) (< i r))
          (non-mem-verified? (q/exists-calculate rproof) lproof rproof i))))

(defn- non-member-right?
  "NonMemberRight."
  [s l i lproof rproof]
  (and (q/nil-word? (:key rproof))
       (= (and (every? #(<= % l) (leaf-key-set s)) (> i l))
          (non-mem-verified? (q/exists-calculate lproof) lproof rproof i))))

(defn non-mem-inv?
  "NonMemInv at leftKey l, rightKey r and inputKey i."
  [s l r i]
  (let [proof-or-nil #(if (contains? (leaf-key-set s) %) (proof-of s %) q/nil-proof)
        lproof (proof-or-nil l)
        rproof (proof-or-nil r)]
    (boolean (or (member-should-falsify? s i lproof rproof)
                 (non-member-in-the-middle? s l r i lproof rproof)
                 (non-member-left? s r i lproof rproof)
                 (non-member-right? s l i lproof rproof)
                 (and (< i r) (not (q/nil-word? (:key lproof))))
                 (and (> i l) (not (q/nil-word? (:key rproof))))))))

(defn for-keys?
  "p over every leftKey and rightKey of state s's leaves and inputKey of Byte; true before
  Init, which has drawn none."
  [s p]
  (or (empty? s)
      (let [ks (set (keys (get-in s [:tree :leafs])))]
        (every? identity (for [l ks r ks i tree-byte] (p l r i))))))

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
         (every? (fn [[a b]] (or (not (< a b)) (q/less-than? (get-in t [:leafs a :key]) (get-in t [:leafs b :key]))))
                 (for [a lk b lk] [a b]))
         (every? #(or (= 1 %) (some (fn [[_ v]] (= v %)) lf) (some (fn [[_ v]] (= v %)) rt)) all))))

(defn- init
  "Before Init has drawn: {}."
  [_]
  [:ready {}])
