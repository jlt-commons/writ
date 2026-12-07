(ns writ.spec-demo.termination-unreachable-spec
  (:require [writ.spec :refer [spec ann graph]]))

(spec writ.spec-demo.termination-unreachable {:test false})

(ann walk [Nat -> Nat]
  {:decreases [(* n n)]
   :ensures (fn [n r] (= r 0))})

(graph counting
  {:states {:value Nat}
   :edges {:value {[walk] #{:value}}}})
