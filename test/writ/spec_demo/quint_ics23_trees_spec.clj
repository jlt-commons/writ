(ns writ.spec-demo.quint-ics23-trees-spec
  "quint's examples/cosmos/ics23/ics23.qnt, module trees: Init draws a set of nodes from
  2..7, keeps its leaves, values them from Byte and hashes the tree; Next changes nothing.
  quint's CI verifies its declared invariants, MemInv and NonMemInv, with TLC.

  Init also draws leftKey and rightKey from the leaves and inputKey from Byte, each
  independent of the others and fixed from then on, since Next keeps every var.  So an
  invariant holds in every reachable state iff it holds over every tree for every choice
  of the three keys: the state here is the tree and its hashes, the 11880 trees Init
  makes, and each invariant ranges over the keys (TLC's 1331640 states, here 11880 states
  times their keys).  TreeProofInv, a val the .qnt states, which quint's CI checks no
  verdict of, is violated: leafToExistsProof compares the leaf's key, not the path's
  child, with 2 * parent, so a leaf two levels down takes its own subtree's hash for its
  sibling's."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-ics23 :as q]))

(spec writ.spec-demo.quint-ics23
  "Random sorted binary trees for ICS-23's proofs."
  {:in {} :out {}})

(graph
  init  {:ready trees}
  trees {:init trees, :next trees})

(on trees
  {:init {:with {idx (powerset (interval 2 7))
                 vs  (fn [_ {:keys [idx]}] (maps-of (q/leaf-keys idx) q/tree-byte))}
          ;; Init's `nondet i = leafKeys.oneOf()` takes no value from no leaves
          :when (fn [s {:keys [idx]}] (and (empty? s) (seq (q/leaf-keys idx))))
          :by   (fn [_ {:keys [idx vs]}]
                  (let [t (q/tree-of idx vs)] {:tree t :node-hashes (q/compute-hashes t)}))}
   :next {:when (fn [s] (seq s))
          :by   (fn [s] s)}})

(defn- leaf-key-set [s] (set (keys (get-in s [:tree :leafs]))))

(defn- proof-of [s k] (q/leaf->exists-proof (:tree s) (:node-hashes s) k))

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

(defn- member-should-falsify? [s i lproof rproof]
  (and (contains? (leaf-key-set s) i)
       (not (non-mem-verified? (q/exists-calculate lproof) lproof rproof i))))

(defn- non-member-in-the-middle? [s l r i lproof rproof]
  (and (not (contains? (leaf-key-set s) i))
       (= (and (every? #(or (<= % l) (>= % r)) (leaf-key-set s)) (< l i) (< i r))
          (non-mem-verified? (q/exists-calculate lproof) lproof rproof i))))

(defn- non-member-left? [s r i lproof rproof]
  (and (q/nil-word? (:key lproof))
       (= (and (every? #(<= r %) (leaf-key-set s)) (< i r))
          (non-mem-verified? (q/exists-calculate rproof) lproof rproof i))))

(defn- non-member-right? [s l i lproof rproof]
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

(defn- for-keys
  "p over every leftKey and rightKey of state s's leaves and inputKey of Byte; true before
  Init, which has drawn none."
  [s p]
  (or (empty? s)
      (let [ks (leaf-key-set s)]
        (every? identity (for [l ks r ks i q/tree-byte] (p l r i))))))

(invariant tree-proof {trees (fn [s] (for-keys s (fn [l r _] (tree-proof-inv? s l r))))})

(invariant mem {trees (fn [s] (for-keys s (fn [_ _ i] (mem-inv? s i))))})

(invariant non-mem {trees (fn [s] (for-keys s (fn [l r i] (non-mem-inv? s l r i))))})

(invariant is-tree {trees (fn [s] (or (empty? s) (q/tree? (:tree s))))})

(model-check {:max-values 6561 :max-heartbeats 20000000})
