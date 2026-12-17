(ns writ.spec-demo.pair-bump-action-spec
  "Action properties of the pair bump by induction over its fork's
  interleavings: each step of either branch, whichever runs first, keeps
  the total from falling, and one of them changes it (writ-c7d.83)."
  (:require [writ.spec :refer [spec graph vars ann temporal]]))

(spec writ.spec-demo.pair-bump
  {:in  {:n (Or 0 1)}
   :out {:done Int}
   :entry run})

(graph
  start                     {:ok (all bump twice)}
  bump                      {:ok bump-again}
  (join bump-again twice)   {:ok settle}
  settle                    {:ok :done})

(vars {total Nat})

(ann bump [Int -> Any])
(ann bump-again [Int -> Any])
(ann twice [Int -> Any])
(ann settle [(Tuple Int Int) -> Any])

;; [][total' >= total]_total
(temporal total-rises
  (always-action (fn [s t v w] (<= (:total v) (:total w))) :keep (fn [s v] (:total v))))

;; [][total' = total]_total
(temporal total-frozen-violated
  (always-action (fn [s t v w] (= (:total v) (:total w))) :keep (fn [s v] (:total v))))
