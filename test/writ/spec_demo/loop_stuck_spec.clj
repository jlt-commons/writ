(ns writ.spec-demo.loop-stuck-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.loop-stuck {:test false})

(ann spin [Nat -> Nat])

