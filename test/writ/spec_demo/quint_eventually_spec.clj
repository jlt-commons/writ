(ns writ.spec-demo.quint-eventually-spec
  "quint's temporalTest.qnt, with no fairness (quint declares none).  eventuallyOne holds,
  n is 1 at once; eventuallyZero does not, and Veil's lasso (integration-tests/veil.md) is
  the cycle 1, 2, 3, 4, 5 back to 1.  eventuallyFive, which the .qnt's comment says holds
  (Apalache's reading, where a behaviour takes `step` forever), does not under TLA+'s
  stuttering, which Veil's checker and writ both take: the counter may stop at 1.  `init`,
  no step of quint's, is fair, as quint's init always runs."
  (:require [writ.spec :refer [spec graph fair temporal]]))

(spec writ.spec-demo.quint-eventually
  "Count round 1 to 5."
  {:in {} :out {}})

(graph
  init {:ready tick}
  tick {:next tick})

(fair :weak init)

(temporal eventually-zero (eventually (fn [s] (= 0 (:n s)))))

(temporal eventually-one (eventually (fn [s] (= 1 (:n s)))))

(temporal eventually-five (eventually (fn [s] (= 5 (:n s)))))
