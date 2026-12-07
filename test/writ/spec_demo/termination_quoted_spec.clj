(ns writ.spec-demo.termination-quoted-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.termination-quoted {:test false})

(ann spin [(List Nat) Symbol -> Nat]
  {:decreases [(count xs)]})
