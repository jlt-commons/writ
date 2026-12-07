(ns writ.spec-demo.termination-square-no-assumption-spec
  (:require [writ.spec :refer [spec ann graph]]))

(spec writ.spec-demo.termination-square {:test false})

(ann walk [Nat -> Nat]
  {:decreases [(* n n)]
   :ensures (fn [n r] (= r 0))})

(graph counting
  {:states {:value Nat}
   :edges {:value {[walk] #{:value}}}})
