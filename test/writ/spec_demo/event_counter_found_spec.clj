(ns writ.spec-demo.event-counter-found-spec
  "The event counter reaching 3, as event-counter-rank-spec has it, with no rank: a check
  with {:synthesize true} finds {start 4, system 3 - s} and proves it."
  (:require [writ.spec :refer [spec graph on invariant ann temporal]]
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
  :invariant bounded)
