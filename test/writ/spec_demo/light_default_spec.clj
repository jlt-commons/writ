(ns writ.spec-demo.light-default-spec
  "cycle-light's default is never taken."
  (:require [writ.spec :refer [spec data ann law]]))

(spec writ.spec-demo.light-default)

(data Light (Red Nat) (Amber Nat) (Green Nat))

(ann cycle-light [Light -> Light])

(law red-goes-green (forall [n Nat] (= [:Green n] (cycle-light [:Red n]))))
