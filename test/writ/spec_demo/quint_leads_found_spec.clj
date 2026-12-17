(ns writ.spec-demo.quint-leads-found-spec
  "tlcLeadsTo.qnt's zeroLeadsToTwo with no rank: a check with {:synthesize true} finds
  quint-leads-rank-spec's (2 at init, then 1 - n) within {0 1} and proves it."
  (:require [writ.spec :refer [spec graph ann fair temporal]]))

(spec writ.spec-demo.quint-leads-rank
  "Count round 0, 1, 2."
  {:in {:n Int} :out {} :entry count-round})

(graph
  init {:ready tick}
  tick {:next tick})

(ann tick [{:n Int} -> Any])

(fair :weak init)

(temporal zero-leads-to-two
  (leads-to (fn [s] (= 0 (:n s))) (fn [s] (= 2 (:n s))))
  :fair [[:weak (or init tick)]]
  :via (or init tick)
  :within (fn [s] (contains? #{0 1} (:n s))))
