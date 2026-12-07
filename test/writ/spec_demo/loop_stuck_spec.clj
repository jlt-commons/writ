(ns writ.spec-demo.loop-stuck-spec
  (:require [writ.spec :refer [spec ann graph]]))

(spec writ.spec-demo.loop-stuck {:test false})

(ann spin [Nat -> Nat])

(graph spinning
  {:states {:value Nat}
   :edges {:value {[spin] #{:value}}}})
