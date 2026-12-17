(ns writ.spec-demo.pair-bump-mc-spec
  "The pair bump model checked: its branches update one var, so the search
  takes every order of their steps, and the certificate states the fork's
  states as where both branches are, as the ranks' do (writ-c7d.14)."
  (:require [writ.spec :refer [spec graph vars invariant ann model-check]]))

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

(invariant settled {settle (fn [_ v] (<= 2 (:total v) 4))
                    bump-again (fn [_ v] (<= 1 (:total v) 2))})

(model-check {})
