(ns writ.spec-demo.ev-dynamic-spec
  "The event counter, its first step reached through resolve from another namespace: not the
  environment, so not proved (writ-c7d.42)."
  (:require [writ.spec :refer [spec graph on invariant ann]]
            [writ.spec-demo.ev-dynamic :as c]))

(spec writ.spec-demo.ev-dynamic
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
