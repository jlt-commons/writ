(ns writ.spec-demo.event-counter-tested-spec
  "The event counter whose :step effect the prover does not read: its obligation is only tested, so the bound is (writ-c7d.27)."
  (:require [writ.spec :refer [spec graph on invariant ann fair temporal]]
            [writ.spec-demo.event-counter :as c]))

(spec writ.spec-demo.event-counter
  "Count up to 3, and again."
  {:in {} :out {}})

(graph
  start {:ready system}
  system {:step system, :reset system})

(ann system [Int -> Any])

(on system
  {:step  {:when (fn [s] (< s 3)) :by (fn [s] (c/step-odd s))}
   :reset {:when (fn [s] (= s 3)) :by (fn [s] (c/reset s))}})

(invariant bounded {system (fn [s] (<= 0 s 3))})

