(ns writ.spec-demo.counter-mc-spec
  "quint's testFixture/veil/counter.qnt (Apache-2.0, Copyright 2022 Informal Systems) model
  checked within its state constraint belowFive.  Veil explores 5 states and reports no
  violation (integration-tests/veil.md); writ searches the same 5 at `system`, and leaves
  nonNegative :inconclusive, as the constraint cut the search at n = 5."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.counter-mc]))

(spec writ.spec-demo.counter-mc
  "Count up from zero."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:step system})

(on system {:step {:when (fn [s] true) :by (fn [s] (writ.spec-demo.counter-mc/step s))}})

;; quint's nonNegative
(invariant non-negative {system (fn [s] (>= s 0))})

(model-check {:constraint {system (fn [s] (< s 5))}})
