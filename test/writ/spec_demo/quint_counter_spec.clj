(ns writ.spec-demo.quint-counter-spec
  "counter.qnt's counter, unbounded: a search of its states never closes (quint bounds it
  with the state constraint belowFive, which writ has no form for), so the search alone
  leaves `reaches-five` unproved; a ranking, 5 - n below five (6 at init), proves it for every
  behaviour, the kernel checking the composition."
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
  :via (or init step)
  :rank {init (fn [s] 6) step (fn [s] (- 5 (:n s)))})

(temporal reaches-five-unranked
  (eventually (fn [s] (>= (:n s) 5)))
  :fair [[:weak step]])
