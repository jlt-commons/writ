(ns writ.spec-demo.loop-macro-exit-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.loop-macro-exit {:test false})

(ann spin [Nat (List Int) -> Int])
