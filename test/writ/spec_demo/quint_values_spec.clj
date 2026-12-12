(ns writ.spec-demo.quint-values-spec
  "quint's testFixture/veil/values_scalars.qnt and values_containers.qnt (Apache-2.0,
  Copyright 2022 Informal Systems): `small`, n < 0, holds at init and breaks after one step.
  Veil reports the violation from 2 distinct states with the trace in
  values_scalars.out and values_containers.out; writ's trace carries the same values as EDN."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-values :as qv]))

(spec writ.spec-demo.quint-values
  "Step a state of every kind of value."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:step system})

(on system {:step {:when (fn [s] true) :by (fn [s] (qv/step s))}})

;; quint's small
(invariant small {system (fn [s] (< (:n s) 0))})

(model-check {})
