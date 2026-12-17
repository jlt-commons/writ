(ns writ.spec-demo.event-tally-rank-spec
  "The event tally reaches 3 under weak fairness of its step: proved by a rank over the
  var, with the bound, an invariant of the var, as its region (writ-c7d.24).  The event
  counter's rank (writ.spec-demo.event-counter-rank-spec), its count moved into a var."
  (:require [writ.spec :refer [spec graph on vars invariant ann temporal]]
            [writ.spec-demo.event-tally :as t]))

(spec writ.spec-demo.event-tally
  "Count up to 3, and again."
  {:in {} :out {}})

(graph
  start {:ready system}
  system {:step system, :reset system})

(ann system [:on -> Any])

(on system
  {:step  {:when (fn [_] (t/below-three?)) :by (fn [v] (t/step v))}
   :reset {:when (fn [_] (t/at-three?)) :by (fn [v] (t/reset v))}})

(vars {tally Int})

(invariant bounded (fn [_ v] (<= 0 (:tally v) 3)))

(temporal reaches-three
  (eventually (system (fn [_ v] (= 3 (:tally v)))))
  :fair [[:weak (or start :step)]]
  :via (or start :step)
  :invariant bounded
  :rank {start (fn [_ v] 4) system (fn [_ v] (- 3 (:tally v)))})
