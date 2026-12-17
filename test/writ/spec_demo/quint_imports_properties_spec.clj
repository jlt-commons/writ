(ns writ.spec-demo.quint-imports-properties-spec
  "quint's testFixture/simulator/properties.qnt, module importsProperties: properties'
  counter, and `belowTwo`, n < 2, which breaks in the state where the observation `two`
  is first reached."
  (:require [writ.spec :refer [spec graph on invariant model-check ann]]
            [writ.spec-demo.quint-counters :as c]))

(spec writ.spec-demo.quint-counters
  "Count from 0 up to 4."
  {:in {} :out {}})

;; the counters' steps
(ann up [Int -> Int])
(ann up-to-four [Int -> Int])

(graph
  from-zero {:ready system}
  system    {:step system})

(on system {:step {:when (fn [n] true) :by (fn [n] (c/up-to-four n))}})

(invariant below-two {system (fn [n] (< n 2))})

(model-check {})
