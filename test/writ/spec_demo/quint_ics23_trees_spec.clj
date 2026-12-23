(ns writ.spec-demo.quint-ics23-trees-spec
  "quint's examples/cosmos/ics23/ics23.qnt, module trees: Init draws a set of nodes from
  2..7, keeps its leaves, values them from Byte and hashes the tree; Next changes nothing.
  quint's CI verifies its declared invariants, MemInv and NonMemInv, with TLC.

  Init also draws leftKey and rightKey from the leaves and inputKey from Byte, each
  independent of the others and fixed from then on, since Next keeps every var.  So an
  invariant holds in every reachable state iff it holds over every tree for every choice
  of the three keys: the state here is the tree and its hashes, the 11880 trees Init
  makes, and each invariant ranges over the keys (TLC's 1331640 states are these trees
  with their keys).  TreeProofInv is quint-ics23-tree-proof-spec's."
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

(invariant mem {trees (fn [s] (t/for-keys? s (fn [_ _ i] (t/mem-inv? s i))))})

(invariant non-mem {trees (fn [s] (t/for-keys? s (fn [l r i] (t/non-mem-inv? s l r i))))})

(model-check {:max-values 6561 :max-heartbeats 20000000})
