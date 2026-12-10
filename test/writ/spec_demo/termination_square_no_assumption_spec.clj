(ns writ.spec-demo.termination-square-no-assumption-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.termination-square {:test false})

(ann walk [Nat -> Nat]
  {:decreases [(* n n)]
   :ensures (fn [n r] (= r 0))})

