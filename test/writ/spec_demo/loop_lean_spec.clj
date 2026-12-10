(ns writ.spec-demo.loop-lean-spec
  "The README's count-to contract: the invariant says only what writ does
  not already know, that i stays at most n and sum follows it. i never
  going below zero, and the measure (- n i), writ finds itself."
  (:require [writ.spec :refer [spec ann loop-spec]]))

(spec writ.spec-demo.loop-count {:test false})

(ann count-to [Nat -> Nat]
  {:ensures (fn [n r] (= r n))})

(loop-spec count-to [i sum]
  {:invariant (fn [i sum] (and (<= i n) (= sum i)))})
