(ns writ.spec-demo.ping-spec
  "Mutually recursive fns: each group terminates, and its laws are run
  and proved through the calls between them."
  (:require [writ.spec :refer [spec data ann law graph]]))

(spec writ.spec-demo.ping)

(data Tree (node (List Tree)))

(ann even-n? [Nat -> Bool])
(ann odd-n? [Nat -> Bool])
(ann tree-size [Tree -> Nat])
(ann forest-size [(List Tree) -> Nat])

(graph sizing {:states {:tree Tree, :n Nat} :edges {:tree {[tree-size] #{:n}}}})

(law two-more-keeps-the-parity
  (forall [n Nat] (= (even-n? (+ n 2)) (even-n? n))))

(law a-number-is-even-or-odd
  (forall [n Nat] (not= (even-n? n) (odd-n? n))))

(law a-tree-is-one-more-than-its-forest
  (forall [ts (List Tree)] (= (tree-size [:node ts]) (inc (forest-size ts)))))

(law a-forest-adds-its-trees
  (forall [t Tree, ts (List Tree)] (= (forest-size (cons t ts)) (+ (tree-size t) (forest-size ts)))))

(law an-empty-forest-has-no-size
  (= 0 (forest-size ())))
