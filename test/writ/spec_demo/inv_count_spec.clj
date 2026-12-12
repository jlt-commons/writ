(ns writ.spec-demo.inv-count-spec
  "The countdown's invariant: no state at tick has a negative count, and the
  run ends at zero.  Proved by induction over the graph's transitions."
  (:require [writ.spec :refer [spec graph invariant ann]]))

(spec writ.spec-demo.inv-count
  {:in    {:n Int}
   :out   {:done Any, :refused Any}
   :entry count-down})

(graph
  start {:go tick, :bad :refused}
  tick  {:more tick, :stop :done})

(ann tick [{:n Int} -> Any])

(invariant counting {tick (fn [s] (<= 0 (:n s)))
                     :done (fn [s] (= 0 (:n s)))})
