(ns writ.spec-demo.loop-macro-exit-spec
  (:require [writ.spec :refer [spec ann graph]]))

(spec writ.spec-demo.loop-macro-exit {:test false})

(ann spin [Nat (List Int) -> Int])
(graph g {:states {:value Nat :l (List Int) :o Int} :edges {:value {[spin :l] #{:o}}}})
