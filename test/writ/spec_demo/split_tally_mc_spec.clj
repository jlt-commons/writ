(ns writ.spec-demo.split-tally-mc-spec
  "The split tally model checked: the fork is past the first step and one
  branch takes two steps, so the search interleaves even-down, less and
  count-up, and the certificate states the fork's, the branches' and the
  join's transitions from the states the search reached at prep."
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

(ann prep [Int -> Any])
(ann even-down [Int -> Any])
(ann less [Int -> Any])
(ann count-up [Int -> Any])
(ann total [(Tuple Int Int) -> Any])

(invariant ordered {total (fn [p] (< (first p) (second p)))
                    :done (fn [t] (< (:low t) (:high t)))})

(model-check {})
