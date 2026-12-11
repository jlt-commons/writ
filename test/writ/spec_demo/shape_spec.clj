(ns writ.spec-demo.shape-spec
  "A component with a data type of its own."
  (:require [writ.spec :refer [spec data ann law graph refine]]))

(spec writ.spec-demo.shape {:test false})

(data Shape (circle Nat) (square Nat))

(ann area [Shape -> Area])

(refine Area Nat)

(graph {:name g})

(law a-square-is-its-side-squared (forall [n Nat] (= (* n n) (area [:square n]))))
