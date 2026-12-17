(ns writ.spec-demo.pair-bump-action-mc-spec
  "Action properties of the pair bump by the model check's certificate: R at
  each position of its fork, where both branches are, closed under each
  branch's step, every one of which meets [A]_v (writ-c7d.83)."
  (:require [writ.spec :refer [spec graph vars ann temporal model-check]]))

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

;; [][total' <= max(total + 1, 2 total)]_total: a step adds one or doubles
(temporal one-or-double
  (always-action (fn [s t v w] (<= (:total w) (max (inc (:total v)) (* 2 (:total v))))) :keep (fn [s v] (:total v))))

;; [][total' <= total + 1]_total: doubling 2 adds two
(temporal one-at-a-time-violated
  (always-action (fn [s t v w] (<= (:total w) (inc (:total v)))) :keep (fn [s v] (:total v))))

;; [][total' = total]_total
(temporal total-frozen-violated
  (always-action (fn [s t v w] (= (:total v) (:total w))) :keep (fn [s v] (:total v))))

(model-check {})
