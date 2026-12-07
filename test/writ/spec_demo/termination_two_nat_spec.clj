(ns writ.spec-demo.termination-two-nat-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.termination-two-nat {:test false})

(ann walk [Nat Nat -> Nat]
  {:decreases [(* n m)]})
