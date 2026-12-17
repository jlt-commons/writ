(ns writ.spec-demo.inv-tick-unannotated-spec
  "The countdown's even total with no ann at tick: the induction ranges over
  whatever shape is inferred for what reaches it."
  (:require [writ.spec :refer [spec graph vars invariant]]))

(spec writ.spec-demo.inv-tick
  {:in    {:n Int}
   :out   {:done Any, :refused Any}
   :entry count-down})

(graph
  start {:go tick, :bad :refused}
  tick  {:more tick, :stop :done})

(vars {total Nat})

(invariant even-total (fn [s v] (even? (:total v))))
