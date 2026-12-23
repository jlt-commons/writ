(ns writ.spec-demo.quint-ics23-trees-spec
  "quint's examples/cosmos/ics23/ics23.qnt, module trees: Init draws a set of nodes from
  2..7, keeps its leaves, values them from Byte and hashes the tree; Next changes nothing.
  quint's CI verifies its declared invariants, MemInv and NonMemInv, with TLC.

  Init also draws leftKey and rightKey from the leaves and inputKey from Byte, each
  independent of the others and fixed from then on, since Next keeps every var.  So an
  invariant holds in every reachable state iff it holds over every tree for every choice
  of the three keys: the state here is the tree and its hashes, the 11880 trees Init
  makes, and each invariant ranges over the keys (TLC's 1331640 states are these trees
  with their keys).  Init is taken in two moves, the nodes and then the values, so 24
  states between hold the leaf sets: drawn at once, the 43263 draws from one state make a
  certificate law that looks each successor up among the 11880 linearly, minutes of it
  (writ-c7d.149).
  TreeProofInv is quint-ics23-tree-proof-spec's."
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

(invariant mem {trees (fn [s] (p/for-keys? s (fn [w _ _ i] (p/mem-inv? w i))))})

(invariant non-mem {trees (fn [s] (p/for-keys? s (fn [w l r i] (p/non-mem-inv? w l r i))))})

(model-check {:max-values 6561 :max-heartbeats 20000000})
