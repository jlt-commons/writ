(ns writ.spec-demo.quint-leads-spec
  "quint's tlcLeadsTo.qnt with `step.weakFair(vars)` as the spec's fairness of `tick`:
  zeroLeadsToTwo and alwaysEventuallyZero hold, zeroLeadsToFive does not, and
  zeroLeadsToTwoNoFairness, which assumes none, is broken by the lasso Veil finds
  (tlcLeadsTo_lasso.out): 0, 1, then 1 forever.  `init`, no step of quint's, is fair."
  (:require [writ.spec :refer [spec graph fair temporal]]))

(spec writ.spec-demo.quint-leads
  "Count round 0, 1, 2."
  {:in {} :out {}})

(graph
  init {:ready tick}
  tick {:next tick})

(fair :weak init)

(temporal zero-leads-to-two
  (leads-to (fn [s] (= 0 (:n s))) (fn [s] (= 2 (:n s))))
  :fair [[:weak tick]])

(temporal always-eventually-zero
  (always (eventually (fn [s] (= 0 (:n s)))))
  :fair [[:weak tick]])

(temporal zero-leads-to-five
  (leads-to (fn [s] (= 0 (:n s))) (fn [s] (= 5 (:n s))))
  :fair [[:weak tick]])

(temporal zero-leads-to-two-no-fairness
  (leads-to (fn [s] (= 0 (:n s))) (fn [s] (= 2 (:n s)))))
