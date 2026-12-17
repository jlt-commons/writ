(ns writ.spec-demo.split-tally-premise-spec
  "The split tally reaches :done once no step takes a value below zero, a
  ◇□[A]_v premise, proved by a rank over its fork's interleavings: A reads
  the value of the branch that moved, as the search's state is its
  (writ-c7d.83)."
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

(ann prep [Int -> Any])
(ann even-down [Int -> Any])
(ann less [Int -> Any])
(ann count-up [Int -> Any])
(ann total [(Tuple Int Int) -> Any])

(temporal finishes-under-premise
  (=> (eventually (always-action (fn [s t] (not (and (int? t) (< t -1))))))
      (eventually :done))
  :fair [[:weak (or start prep even-down less count-up total)]]
  :rank {start (fn [s] 5) prep (fn [s] 4) even-down (fn [s] 2) less (fn [s] 1)
         count-up (fn [s] 1) total (fn [s] 0)})
