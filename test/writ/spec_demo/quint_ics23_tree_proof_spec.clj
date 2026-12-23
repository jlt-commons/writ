(ns writ.spec-demo.quint-ics23-tree-proof-spec
  "quint's examples/cosmos/ics23/ics23.qnt, module trees, as quint-ics23-trees-spec draws
  it.  TreeProofInv, a val the .qnt states, which quint's CI checks no verdict of, is
  violated: leafToExistsProof compares the leaf's key, not the path's child, with
  2 * parent, so a leaf two levels down takes its own subtree's hash for its sibling's."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-ics23-trees :as t]
            [writ.spec-demo.quint-ics23-trees-props :as p]))

(spec writ.spec-demo.quint-ics23-trees
  "Random sorted binary trees for ICS-23's proofs."
  {:in {} :out {}})

(graph
  init   {:ready start}
  start  {:pick-nodes valued}
  valued {:pick-values trees}
  trees  {:next trees})

;; Init, its two nondets in turn: the nodes, of which the leaves are kept (all the tree
;; is made of), then the leaves' values
(on start
  {:pick-nodes {:with {idx (powerset (interval 2 7))}
                ;; Init's `nondet i = leafKeys.oneOf()` takes no value from no leaves
                :when (fn [_ {:keys [idx]}] (seq (t/leaf-keys idx)))
                :by   (fn [_ {:keys [idx]}] {:leaf-keys (t/leaf-keys idx)})}})

(on valued
  {:pick-values {:with {vs (fn [s] (maps-of (:leaf-keys s) t/tree-byte))}
                 :by   (fn [s {:keys [vs]}] (t/init-tree (:leaf-keys s) vs))}})

(on trees
  {:next {:by (fn [s] s)}})

(invariant tree-proof {trees (fn [s] (p/for-keys? s (fn [w l r _] (p/tree-proof-inv? w l r))))})

(model-check {:max-values 6561 :max-heartbeats 20000000})
