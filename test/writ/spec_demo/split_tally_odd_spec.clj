(ns writ.spec-demo.split-tally-odd-spec
  "The split tally with an invariant a branch breaks: less is given what
  even-down makes, never odd.  The search finds the
  state inside the fork, count-up yet to run or run already, and gives the
  shortest run to it, replayed."
  (:require [writ.spec :refer [spec graph invariant ann model-check]]))

(spec writ.spec-demo.split-tally
  {:in  {:n (Or 0 1 2 3)}
   :out {:done {:low Int, :high Int}}})

(graph
  start                   {:ok prep}
  prep                    {:ok (all even-down count-up)}
  even-down               {:ok less}
  (join less count-up)    {:ok total}
  total                   {:ok :done})

(invariant odd-input {less (fn [h] (odd? h))})

(model-check {})
