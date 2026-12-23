(ns writ.spec-demo.quint-ics23-trees-props
  "quint's examples/cosmos/ics23/ics23.qnt, module trees: its invariants over a state of
  writ.spec-demo.quint-ics23-trees, at leftKey l, rightKey r and inputKey i.  Each is read
  through a view of the state, {:ks leaf keys :proofs {k (leafToExistsProof k)}}, made once
  per state: the .qnt's leafToExistsProof(k) is a fn of the state and k alone."
  (:require [writ.spec-demo.quint-ics23 :as q]
            [writ.spec-demo.quint-ics23-trees :as t]))

(defn view
  "State s's leaf keys and the exists proof of each."
  [s]
  (let [ks (set (keys (get-in s [:tree :leafs])))]
    {:ks ks :proofs (into {} (for [k ks] [k (t/leaf->exists-proof (:tree s) (:node-hashes s) k)]))}))

(defn tree-proof-inv?
  "TreeProofInv: the proofs of l and r calculate one root."
  [{:keys [ks proofs]} l r]
  (or (not (and (contains? ks l) (contains? ks r)))
      (= (q/exists-calculate (proofs l)) (q/exists-calculate (proofs r)))))

(defn mem-inv?
  "MemInv."
  [{:keys [ks proofs]} i]
  (or (not (contains? ks i))
      (let [proof (proofs i)]
        (q/verify-membership? (q/exists-calculate proof) proof [i] (:value proof)))))

(defn- non-mem-verified? [root lproof rproof i]
  (q/verify-non-membership? root {:key [i] :left lproof :right rproof} [i]))

(defn- member-should-falsify?
  "MemberShouldFalsify."
  [ks i lproof rproof]
  (and (contains? ks i)
       (not (non-mem-verified? (q/exists-calculate lproof) lproof rproof i))))

(defn- non-member-in-the-middle?
  "NonMemberInTheMiddle."
  [ks l r i lproof rproof]
  (and (not (contains? ks i))
       (= (and (every? #(or (<= % l) (>= % r)) ks) (< l i) (< i r))
          (non-mem-verified? (q/exists-calculate lproof) lproof rproof i))))

(defn- non-member-left?
  "NonMemberLeft."
  [ks r i lproof rproof]
  (and (q/nil-word? (:key lproof))
       (= (and (every? #(<= r %) ks) (< i r))
          (non-mem-verified? (q/exists-calculate rproof) lproof rproof i))))

(defn- non-member-right?
  "NonMemberRight."
  [ks l i lproof rproof]
  (and (q/nil-word? (:key rproof))
       (= (and (every? #(<= % l) ks) (> i l))
          (non-mem-verified? (q/exists-calculate lproof) lproof rproof i))))

(defn non-mem-inv?
  "NonMemInv."
  [{:keys [ks proofs]} l r i]
  (let [lproof (get proofs l q/nil-proof)
        rproof (get proofs r q/nil-proof)]
    (boolean (or (member-should-falsify? ks i lproof rproof)
                 (non-member-in-the-middle? ks l r i lproof rproof)
                 (non-member-left? ks r i lproof rproof)
                 (non-member-right? ks l i lproof rproof)
                 (and (< i r) (not (q/nil-word? (:key lproof))))
                 (and (> i l) (not (q/nil-word? (:key rproof))))))))

(defn for-keys?
  "(p view l r i) over every leftKey and rightKey of state s's leaves and inputKey of Byte;
  true before Init has made the tree, and drawn no keys."
  [s p]
  (or (not (:tree s))
      (let [w (view s)]
        (every? identity (for [l (:ks w) r (:ks w) i t/tree-byte] (p w l r i))))))
