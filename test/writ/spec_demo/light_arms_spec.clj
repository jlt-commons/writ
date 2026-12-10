(ns writ.spec-demo.light-arms-spec
  "go steps from Red alone, so its :Amber arm is never taken."
  (:require [writ.spec :refer [spec data ann law]]))

(spec writ.spec-demo.light-arms)

(data Light (Red Nat) (Amber Nat) (Green Nat))

(ann go [Red -> Green])

(law go-keeps-the-count (forall [l Red] (= (second l) (second (go l)))))
