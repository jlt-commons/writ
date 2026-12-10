(ns writ.spec-demo.kernel-total-spec
  "A spec that asks for :total, whose laws writ proves, but two of whose fns writ only
   tests for totality: double-all and label, which writ's kernel proves total
   (writ.lean.clj-model-laws-test)."
  (:require [writ.spec :refer [spec data ann law graph]]))

(spec writ.spec-demo.kernel-laws {:require :total})

(data Shape (circle Nat) (rect Nat Nat))

(ann add [Int Int -> Int])
(ann double-all [(List Nat) -> (List Nat)])
(ann total [(List Nat) -> Nat])
(ann label [{:name String :n Nat} -> String])
(ann shape-area [Shape -> Nat])
(ann clamp [Int Int Int -> Int])

(graph labelling {:states {:list (List Nat), :label String} :edges {}})

(law add-commutes (forall [a Int, b Int] (= (add a b) (add b a))))

(law double-all-keeps-the-count (forall [xs (List Nat)] (= (count (double-all xs)) (count xs))))
