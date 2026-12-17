(ns writ.spec-demo.ticker-forever-spec
  "A reactive spec with no end of states and no deadlock: a search of it stops at
  max-states or its budget, and the law falls back to sampled runs (writ-c7d.99)."
  (:require [writ.spec :refer [spec graph on]]))

(spec writ.spec-demo.ticker-forever
  "Count ticks from outside, for ever."
  {:in {} :out {}})

(graph
  start {:ok wait}
  wait  {:tick wait})

(on wait {:tick {:by (fn [x] (update x :n inc))}})
