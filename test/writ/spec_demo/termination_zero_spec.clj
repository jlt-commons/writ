(ns writ.spec-demo.termination-zero-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.termination-zero {:test false})

(ann walk [-> Nat]
  {:decreases [0]})
