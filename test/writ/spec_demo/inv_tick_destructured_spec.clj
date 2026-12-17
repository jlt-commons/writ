(ns writ.spec-demo.inv-tick-destructured-spec
  "The countdown's invariants with their parameters destructured; positive is
  false, the count reaching 0 at tick."
  (:require [writ.spec :refer [spec graph vars invariant ann]]))

(spec writ.spec-demo.inv-tick
  {:in    {:n Int}
   :out   {:done Any, :refused Any}
   :entry count-down})

(graph
  start {:go tick, :bad :refused}
  tick  {:more tick, :stop :done})

(vars {total Nat})

(ann tick [{:n Int} -> Any])

(invariant even-total (fn [_ {:keys [total]}] (even? total)))

(invariant counting {tick (fn [{:keys [n]}] (<= 0 n))})

;; false: the count reaches 0 at tick
(invariant positive {tick (fn [{:keys [n]}] (pos? n))})
