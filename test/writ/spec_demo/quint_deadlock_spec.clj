(ns writ.spec-demo.quint-deadlock-spec
  "quint's testFixture/apalache/deadlock.qnt: n counts up from 1 while n < 5, and then no
  step is enabled.  Apalache reports that state as a deadlock; TLC and Veil do not
  (veil.md, 'Finds no deadlock where every state has a successor').  writ's check, as
  Apalache, says the run gets stuck at 5."
  (:require [writ.spec :refer [spec graph on invariant model-check ann]]
            [writ.spec-demo.quint-counters :as c]))

(spec writ.spec-demo.quint-counters
  "Count up from 1 to 5."
  {:in {} :out {}})

;; the counters' steps
(ann up [Int -> Int])
(ann up-to-four [Int -> Int])

(graph
  from-one {:ready system}
  system   {:step system})

(on system {:step {:when (fn [n] (< n 5)) :by (fn [n] (c/up n))}})

(invariant positive {system (fn [n] (pos? n))})

(model-check {})
