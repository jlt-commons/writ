(ns writ.spec-demo.loop-states-spec
  (:require [writ.spec :refer [spec ann loop-spec law]]))

(spec writ.spec-demo.loop-states {:test false})

(ann busy-trips [Nat -> Nat]
  {:ensures (fn [n r] (<= r n))})

(loop-spec busy-trips [i state k]
  {:invariant (fn [i state k] (<= k (- n i)))
   :decreases [i]})

(law busy-trips-halves
  (forall [n Nat] (= (busy-trips n) (quot n 2))))
