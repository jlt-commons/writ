(ns writ.spec-demo.measured-parity-spec
  (:require [writ.spec :refer [spec ann graph law refine]]))

(spec writ.spec-demo.measured-parity {:test false})

(ann walk [N Nat -> Answer]
  {:decreases [(- n (* 2 i))]
   :requires (fn [total offset] (<= (* 2 offset) total))})

(refine Answer Int)
(refine N Nat)

(graph {:name parity})

(law parity
  (forall [n Nat, i Nat]
    (=> (<= (* 2 i) n)
        (= (walk n i) (mod n 2)))))
