(ns writ.spec-demo.pair-bump-rank-spec
  "The pair bump reaches :done, proved by a rank over its fork's
  interleavings, the shared var among each state's: a branch's step lowers
  the sum of the branches' ranks whichever runs first, and the region's
  invariant, model checked, bounds the total at settle in every order (writ-c7d.83)."
  (:require [writ.spec :refer [spec graph vars invariant ann temporal model-check]]))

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

(invariant settled {settle (fn [_ v] (<= 2 (:total v) 4))})

(model-check {})

(temporal finishes (eventually :done)
  :fair [[:weak (or start bump bump-again twice settle)]]
  :invariant settled
  :rank {start (fn [s] 5) bump (fn [s] 2) bump-again (fn [s] 1) twice (fn [s] 1) settle (fn [s] 0)})
