(ns writ.spec-demo.quint-properties-spec
  "quint's testFixture/simulator/properties.qnt: n counts from 0 to 4 and stays there.
  nonNegative and belowFive hold; the observation `two` is reached and `negative` never is
  (veil.md, 'Observations').  An observation is a state the search looks for: writ's state search takes
  it as its goal and stops at the first state that meets it, with the trace there.
  belowTwo is in quint-imports-properties-spec."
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

(invariant non-negative {system (fn [n] (>= n 0))})
(invariant below-five {system (fn [n] (< n 5))})

;; the observations two (n == 2) and negative (n < 0) are searched for as goals
;; (writ.quint-sweep-test)

(model-check {})
