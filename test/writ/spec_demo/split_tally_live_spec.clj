(ns writ.spec-demo.split-tally-live-spec
  "The split tally's liveness over its fork: a behaviour interleaves the
  branches, and with each step weakly fair every one reaches :done.  Leave
  `less` out of the fairness and a behaviour may stop inside the fork,
  even-down done, less never taken, for ever."
  (:require [writ.spec :refer [spec graph ann temporal]]))

(spec writ.spec-demo.split-tally
  {:in  {:n (Or 0 1 2 3)}
   :out {:done {:low Int, :high Int}}})

(graph
  start                   {:ok prep}
  prep                    {:ok (all even-down count-up)}
  even-down               {:ok less}
  (join less count-up)    {:ok total}
  total                   {:ok :done})

(temporal finishes (eventually :done)
  :fair [[:weak (or start prep even-down less count-up total)]])

(temporal stalls (eventually :done)
  :fair [[:weak (or start prep even-down count-up total)]])

(temporal halves-first (leads-to even-down less)
  :fair [[:weak (or start prep even-down less count-up total)]])
