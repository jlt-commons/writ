(ns writ.spec-demo.termination-requires-spec
  (:require [writ.spec :refer [spec ann assume]]))

(spec writ.spec-demo.termination-requires {:test false})

(ann walk [Int -> Int]
  {:decreases [n]
   :requires (fn [n] (<= 0 (* n n)))
   :ensures (fn [n r] (= r 0))})

(assume square-nonneg
  (forall [n Int] (<= 0 (* n n))))
