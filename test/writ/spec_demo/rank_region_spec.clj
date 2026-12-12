(ns writ.spec-demo.rank-region-spec
  "A rank whose region needs an invariant (writ-c7d.23): `step` ranges over {:n Int},
  where 5 - n is no natural number past 5; the invariant `bounded`, 0 <= n <= 5, proved
  by induction, is the region the proof assumes, as Quint's wf1_inv assumes its inv.
  `reaches-five-unbounded`, the same rank with no invariant, is not proved."
  (:require [writ.spec :refer [spec graph ann fair invariant temporal]]))

(spec writ.spec-demo.rank-region
  "Count up to 5."
  {:in {:n Int} :out {} :entry count-to-five})

(graph
  init {:ready step}
  step {:next step})

(ann step [{:n Int} -> Any])

(fair :weak init)

(invariant bounded {step (fn [s] (<= 0 (:n s) 5))})

(temporal reaches-five
  (eventually (step (fn [s] (= 5 (:n s)))))
  :fair [[:weak (or init step)]]
  :via (or init step)
  :invariant bounded
  :rank {init (fn [s] 6) step (fn [s] (- 5 (:n s)))})

(temporal reaches-five-unbounded
  (eventually (step (fn [s] (= 5 (:n s)))))
  :fair [[:weak (or init step)]]
  :via (or init step)
  :rank {init (fn [s] 6) step (fn [s] (- 5 (:n s)))})
