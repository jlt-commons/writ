(ns writ.spec-demo.event-counter-held-rank-spec
  "The event counter reaches 3, where it may then hold: :hold is enabled only at the
  goal, so its rank obligation's hypothesis (out of the goal, and :hold enabled) no
  state meets, and it holds vacuously (writ-c7d.41)."
  (:require [writ.spec :refer [spec graph on invariant ann temporal]]
            [writ.spec-demo.event-counter :as c]))

(spec writ.spec-demo.event-counter
  "Count up to 3, then hold."
  {:in {} :out {}})

(graph
  start {:ready system}
  system {:step system, :hold system})

(ann system [Int -> Any])

(on system
  {:step {:when (fn [s] (< s 3)) :by (fn [s] (c/step s))}
   :hold {:when (fn [s] (= s 3)) :by (fn [s] (c/hold s))}})

(invariant bounded {system (fn [s] (<= 0 s 3))})

(temporal reaches-three
  (eventually (system (fn [s] (= 3 s))))
  :fair [[:weak (or start :step)]]
  :via (or start :step)
  :invariant bounded
  :rank {start (fn [s] 4) system (fn [s] (- 3 s))})
