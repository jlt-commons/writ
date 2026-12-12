(ns writ.spec-demo.ev-outside-spec
  "The event counter, with a driver of its first step in another namespace: not the
  environment, so not proved (writ-c7d.42)."
  (:require [writ.spec :refer [spec graph on invariant ann]]
            [writ.spec-demo.ev-outside :as c]))

(spec writ.spec-demo.ev-outside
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
