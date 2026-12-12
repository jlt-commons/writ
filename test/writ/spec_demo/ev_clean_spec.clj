(ns writ.spec-demo.ev-clean-spec
  "The event counter, its first step called by a helper of this spec, by a test and by
  writ.run, none of them a driver of the code: proved as the counter is (writ-c7d.42)."
  (:require [writ.spec :refer [spec graph on invariant ann]]
            [writ.spec-demo.ev-clean :as c]))

(defn first-count
  "The count the first step starts at."
  []
  (second (c/start nil)))

(spec writ.spec-demo.ev-clean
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
