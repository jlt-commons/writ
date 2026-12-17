(ns writ.spec-demo.quint-counter-found-spec
  "counter.qnt's counter, unbounded, with reaches-five given no rank: a check with
  {:synthesize true} finds quint's (6 at init, then 5 - n) over the states it searched,
  and proves it (writ.spec.rank-search)."
  (:require [writ.spec :refer [spec graph ann fair temporal]]))

(spec writ.spec-demo.quint-counter
  "Count up from 0."
  {:in {:n Int} :out {} :entry count-up})

(graph
  init {:ready step}
  step {:next step})

(ann step [{:n Int} -> Any])

(fair :weak init)

(temporal reaches-five
  (eventually (fn [s] (>= (:n s) 5)))
  :fair [[:weak (or init step)]]
  :via (or init step))
