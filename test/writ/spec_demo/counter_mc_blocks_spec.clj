(ns writ.spec-demo.counter-mc-blocks-spec
  "A counter that wraps from 3 to 0: every state its runs reach searched, and nonNegative
  proved by the reachable set, in blocks of two states."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.counter-mc]))

(spec writ.spec-demo.counter-mc
  "Count up from zero, to 3, and again."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:step system, :reset system})

(on system
  {:step  {:when (fn [s] (< s 3)) :by (fn [s] (writ.spec-demo.counter-mc/step s))}
   :reset {:when (fn [s] (= s 3)) :by (fn [s] 0)}})

(invariant non-negative {system (fn [s] (>= s 0))})

(model-check {:chunk 2})
