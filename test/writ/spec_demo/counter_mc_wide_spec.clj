(ns writ.spec-demo.counter-mc-wide-spec
  "A counter that jumps by any of 0 .. 20, mod 21: each state has 21 successors, so the
  certificate's laws look a successor up in a set of a state's hinted states
  (writ.spec.model-states/witness-in-set)."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.counter-mc]))

(spec writ.spec-demo.counter-mc
  "Count from zero, by jumps."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:jump system})

(on system
  {:jump {:with {d (interval 0 20)} :by (fn [s {:keys [d]}] (mod (+ s d) 21))}})

(invariant in-range {system (fn [s] (<= 0 s 20))})

(model-check {})
