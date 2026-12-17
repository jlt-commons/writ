(ns writ.spec-demo.quint-escaped-name-spec
  "The escapedName module of quint's integration-tests/veil.md: n is 1 from init and never
  changes, and the invariant `safety`, n == 0, is violated.  (The test is of Veil writing a
  Lean keyword back under its Quint name; writ keeps a name as it is written.)"
  (:require [writ.spec :refer [spec graph on invariant model-check ann]]))

(spec writ.spec-demo.quint-counters
  "Stay at 1."
  {:in {} :out {}})

;; the counters' steps
(ann up [Int -> Int])
(ann up-to-four [Int -> Int])

(graph
  from-one {:ready system}
  system   {:step system})

(on system {:step {:when (fn [n] true) :by (fn [n] n)}})

(invariant safety {system (fn [n] (= n 0))})

(model-check {})
