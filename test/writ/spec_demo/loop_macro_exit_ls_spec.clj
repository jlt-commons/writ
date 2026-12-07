(ns writ.spec-demo.loop-macro-exit-ls-spec
  (:require [writ.spec :refer [spec ann graph loop-spec]]))

(spec writ.spec-demo.loop-macro-exit {:test false})

(ann spin [Nat (List Int) -> Int])
(loop-spec spin [i] {:invariant (fn [i] true) :decreases [i]})
(graph g {:states {:value Nat :l (List Int) :o Int} :edges {:value {[spin :l] #{:o}}}})
