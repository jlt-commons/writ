(ns writ.spec-demo.event-counter-rank-spec
  "The event counter, which may also hold its count, reaches 3, under weak fairness: proved by its rank, with the bound as its region; the first step is code (writ-c7d.27)."
  (:require [writ.spec :refer [spec graph on invariant ann fair temporal]]
            [writ.spec-demo.event-counter :as c]))

(spec writ.spec-demo.event-counter
  "Count up to 3, and again."
  {:in {} :out {}})

(graph
  start {:ready system}
  system {:step system, :hold system})

(ann system [Int -> Any])

(on system
  {:step  {:when (fn [s] (< s 3)) :by (fn [s] (c/step s))}
   :hold  {:by (fn [s] (c/hold s))}})

(invariant bounded {system (fn [s] (<= 0 s 3))})

(temporal reaches-three
  (eventually (system (fn [s] (= 3 s))))
  :fair [[:weak (or start :step)]]
  :via (or start :step)
  :invariant bounded
  :rank {start (fn [s] 4) system (fn [s] (- 3 s))})
