(ns writ.spec-demo.event-tally-found-spec
  "The event tally reaching 3, its count a var, with no rank: a check with {:synthesize
  true} finds {start 4, system 3 - tally} over the var and proves it."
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
  :invariant bounded)
