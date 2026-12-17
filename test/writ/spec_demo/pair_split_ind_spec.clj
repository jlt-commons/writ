(ns writ.spec-demo.pair-split-ind-spec
  "The pair split's invariant by induction: `a-untouched` is kept by each
  transition read on its own, right's steps touching no `a`, but left may
  run before right-again is reached, so it does not hold.  The fork's
  branches update the vars, and the induction does not state their
  interleavings: it is unproved, not proved."
  (:require [writ.spec :refer [spec graph vars invariant ann]]))

(spec writ.spec-demo.pair-split
  {:in  {:n (Or 0 1)}
   :out {:done Int}
   :entry run})

(graph
  start                     {:ok (all right left)}
  right                     {:ok right-again}
  (join left right-again)   {:ok finish}
  finish                    {:ok :done})

(vars {a Nat, b Nat})

(ann left [Int -> Any])
(ann right [Int -> Any])
(ann right-again [Int -> Any])
(ann finish [(Tuple Int Int) -> Any])

(invariant a-untouched {right-again (fn [_ v] (zero? (:a v)))}
  :by [{start (fn [_ v] (zero? (:a v))) right (fn [_ v] (zero? (:a v)))}])
