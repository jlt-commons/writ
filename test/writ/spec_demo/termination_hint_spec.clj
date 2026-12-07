(ns writ.spec-demo.termination-hint-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.termination-hint {:test false})

(ann walk [Nat -> Nat]
  {:decreases [(* n n)]})
