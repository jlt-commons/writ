(ns writ.spec-demo.quint-violate-on-five-spec
  "quint's testFixture/apalache/violateOnFive.qnt: n counts up from 1 and `inv`, n < 5,
  breaks after 4 steps.  Veil's bounded check (violate_on_five_symbolic.out, veil.md) finds
  inv holding in every execution of up to 3 steps and broken at 5, with the trace 1 to 5.
  writ's :max-steps counts init's position too, so quint's 5 steps are 6 here."
  (:require [writ.spec :refer [spec graph on invariant model-check ann]]
            [writ.spec-demo.quint-counters :as c]))

(spec writ.spec-demo.quint-counters
  "Count up from 1."
  {:in {} :out {}})

;; the counters' steps
(ann up [Int -> Int])
(ann up-to-four [Int -> Int])

(graph
  from-one {:ready system}
  system   {:step system})

(on system {:step {:when (fn [n] true) :by (fn [n] (c/up n))}})

(invariant inv {system (fn [n] (< n 5))})

(model-check {:max-steps 6})
