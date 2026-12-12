(ns writ.spec-demo.event-counter-driven-spec
  "The event counter with a target fn that drives its first step, a driver the spec names no :entry for: not proved (writ-c7d.27)."
  (:require [writ.spec :refer [spec graph on invariant ann fair temporal]]
            [writ.spec-demo.event-counter-driven :as c]))

(spec writ.spec-demo.event-counter-driven
  "Count up to 3, and again."
  {:in {} :out {}})

(graph
  start {:ready system}
  system {:step system, :reset system})

(ann system [Int -> Any])

(on system
  {:step  {:when (fn [s] (< s 3)) :by (fn [s] (c/step s))}
   :reset {:when (fn [s] (= s 3)) :by (fn [s] (c/reset s))}})

(invariant bounded {system (fn [s] (<= 0 s 3))})

