(ns writ.spec-demo.loop-arms-spec
  (:require [writ.spec :refer [spec ann loop-spec law]]))

(spec writ.spec-demo.loop-arms {:test false})

(ann pairs [Nat -> Nat]
  {:ensures (fn [n r] (<= r n))})

;; k counts the trips, and a trip takes i down by one or two
(loop-spec pairs [i k]
  {:invariant (fn [i k] (<= k (- n i)))
   :decreases [i]})

(law pairs-halves
  (forall [n Nat] (= (pairs n) (quot (inc n) 2))))
