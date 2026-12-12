(ns writ.spec-demo.quint-leads-rank-spec
  "tlcLeadsTo.qnt's zeroLeadsToTwo proved by a ranking, as quint's TemporalProofs.lean
  proves ewd840's liveness: from 0 or 1 the counter stays in {0 1} until it reaches 2,
  each step lowering the rank (2 at init, then 1 - n), and the weak fairness of
  init or tick, Next as Lentil's wf1 takes it, keeps it moving."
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
  :within (fn [s] (contains? #{0 1} (:n s)))
  :rank {init (fn [s] 2) tick (fn [s] (- 1 (:n s)))})
