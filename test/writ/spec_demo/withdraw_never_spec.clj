(ns writ.spec-demo.withdraw-never-spec
  "A failure no input can reach: an earlier one always wins."
  (:require [writ.spec :refer [spec ann data graph fails refine]]))

(spec writ.spec-demo.withdraw {:test false})

(data Result (Ok Int) (Zero) (Empty) (Insufficient) (Broke))

(ann withdraw [Balance Nat -> Result])

(refine Balance Nat)

(graph {:name withdrawing})

(fails withdraw :Zero (fn [bal amt] (zero? amt)))
(fails withdraw :Broke (fn [bal amt] (and (zero? amt) (< bal 3))))
