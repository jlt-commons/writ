(ns writ.spec-demo.termination-false-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.termination-false {:test false})

(ann walk [Nat -> Nat]
  {:decreases [(* 0 0)]
   :ensures (fn [n r] (= r 0))})

