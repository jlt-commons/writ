(ns writ.spec-demo.termination-false-spec
  (:require [writ.spec :refer [spec ann graph]]))

(spec writ.spec-demo.termination-false {:test false})

(ann walk [Nat -> Nat]
  {:decreases [(* 0 0)]
   :ensures (fn [n r] (= r 0))})

(graph counting
  {:states {:value Nat}
   :edges {:value {[walk] #{:value}}}})
