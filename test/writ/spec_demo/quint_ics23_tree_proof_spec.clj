(ns writ.spec-demo.quint-ics23-tree-proof-spec
  "quint's examples/cosmos/ics23/ics23.qnt, module trees, as quint-ics23-trees-spec draws
  it.  TreeProofInv, a val the .qnt states, which quint's CI checks no verdict of, is
  violated: leafToExistsProof compares the leaf's key, not the path's child, with
  2 * parent, so a leaf two levels down takes its own subtree's hash for its sibling's."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-ics23-trees :as t]))

(spec writ.spec-demo.quint-ics23-trees
  "Random sorted binary trees for ICS-23's proofs."
  {:in {} :out {}})

(graph
  init  {:ready start}
  start {:init trees}
  trees {:next trees})

(on start
  {:init {:with {idx (powerset (interval 2 7))
                 vs  (fn [_ {:keys [idx]}] (maps-of (t/leaf-keys idx) t/tree-byte))}
          ;; Init's `nondet i = leafKeys.oneOf()` takes no value from no leaves
          :when (fn [_ {:keys [idx]}] (seq (t/leaf-keys idx)))
          :by   (fn [_ {:keys [idx vs]}] (t/init-tree idx vs))}})

(on trees
  {:next {:by (fn [s] s)}})

(invariant tree-proof {trees (fn [s] (t/for-keys? s (fn [l r _] (t/tree-proof-inv? s l r))))})

(model-check {:max-values 6561 :max-heartbeats 20000000})
