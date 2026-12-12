(ns writ.spec-demo.ticker-spec
  "A reactive spec that deadlocks: after three ticks no event is enabled
  at `wait`, a wait step, and the check reports it (ticker#deadlock)."
  (:require [writ.spec :refer [spec graph on]]))

(spec writ.spec-demo.ticker
  "Count ticks from outside."
  {:in {} :out {}})

(graph
  start {:ok wait}
  wait  {:tick wait})

(on wait {:tick {:when (fn [x] (< (:n x) 3)) :by (fn [x] (update x :n inc))}})
