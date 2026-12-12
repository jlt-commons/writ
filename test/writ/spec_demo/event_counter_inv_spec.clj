(ns writ.spec-demo.event-counter-inv-spec
  "A counter the environment drives, its bound proved by induction: nothing but the events moves it, and the first step's code gives only :ready (writ-c7d.27)."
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
  {:step  {:when (fn [s] (< s 3)) :by (fn [s] (c/step s))}
   :reset {:when (fn [s] (= s 3)) :by (fn [s] (c/reset s))}})

(invariant bounded {system (fn [s] (<= 0 s 3))})

