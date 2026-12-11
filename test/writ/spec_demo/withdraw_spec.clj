(ns writ.spec-demo.withdraw-spec
  "Declared failures: each says exactly when the fn returns it."
  (:require [writ.spec :refer [spec ann data graph law fails refine]]))

(spec writ.spec-demo.withdraw {:test false})

(data Result (Ok Int) (Zero) (Empty) (Insufficient) (Broke))

(ann withdraw [Balance Nat -> Result])

(refine Balance Nat)

(graph {:name withdrawing})

(fails withdraw :Zero (fn [bal amt] (zero? amt)))
(fails withdraw :Empty (fn [bal amt] (zero? bal)))
(fails withdraw :Insufficient (fn [bal amt] (< bal amt)))

(law withdrawing-leaves-the-rest
  (forall [bal Nat, amt Nat]
    (=> (and (pos? amt) (<= amt bal)) (= [:Ok (- bal amt)] (withdraw bal amt)))))
