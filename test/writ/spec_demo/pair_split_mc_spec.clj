(ns writ.spec-demo.pair-split-mc-spec
  "The pair split's invariants by model check: `b-counted` holds at right-again
  whichever branch runs first, but `a-untouched` does not, as left may run
  before right-again is reached, and the vars are shared by every branch."
  (:require [writ.spec :refer [spec graph vars invariant ann model-check]]))

(spec writ.spec-demo.pair-split
  {:in  {:n (Or 0 1)}
   :out {:done Int}
   :entry run})

(graph
  start                     {:ok (all left right)}
  right                     {:ok right-again}
  (join left right-again)   {:ok finish}
  finish                    {:ok :done})

(vars {a Nat, b Nat})

(ann left [Int -> Any])
(ann right [Int -> Any])
(ann right-again [Int -> Any])
(ann finish [(Tuple Int Int) -> Any])

(invariant b-counted {right-again (fn [_ v] (= 1 (:b v)))})

(invariant a-untouched {right-again (fn [_ v] (zero? (:a v)))})

(model-check {})
