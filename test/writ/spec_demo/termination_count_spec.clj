(ns writ.spec-demo.termination-count-spec
  (:require [writ.spec :refer [spec ann graph]]))

(spec writ.spec-demo.termination-count {:test false})

(ann walk-list [(List Nat) -> Nat]
  {:decreases [(count xs)]
   :ensures (fn [xs r] (= r 0))})

(graph counting
  {:states {:items (List Nat) :done Nat}
   :edges {:items {[walk-list] #{:done}}}})
