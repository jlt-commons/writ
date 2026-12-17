(ns writ.spec-demo.pair-bump-odd-spec
  "The pair bump with an invariant only one order of its branches keeps:
  doubling last gives 4, but doubling first gives 2, a violation the
  search finds in an interleaving."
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

(invariant doubled-last {settle (fn [_ v] (= 4 (:total v)))})

(model-check {})
