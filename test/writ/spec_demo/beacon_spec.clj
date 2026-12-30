(ns writ.spec-demo.beacon-spec
  "What an event's fn may not do is told by the search of the runs alone: the `turn` the
  spec rejects leaves no event enabled, which only beacon#deadlock sees."
  (:require [writ.spec :refer [spec graph on ann rejects]]
            [writ.spec-demo.beacon :as b]))

(spec writ.spec-demo.beacon
  "Turn on every signal."
  {:in {:n 0} :out {}})

(ann turn [{:n Int} -> {:n Int}])

(graph
  lit {:turn lit})

(on lit {:turn {:when (fn [s] (< (:n s) 3)) :by (fn [s] (b/turn s))}})

(rejects turn (fn [s] {:n 3}))
