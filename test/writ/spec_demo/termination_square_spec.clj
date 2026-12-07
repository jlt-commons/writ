(ns writ.spec-demo.termination-square-spec
  (:require [writ.spec :refer [spec ann graph assume]]))

(spec writ.spec-demo.termination-square {:test false})

(ann walk [Nat -> Nat]
  {:decreases [(* n n)]
   :ensures (fn [n r] (= r 0))})

(assume square-step
  (forall [n Nat]
    (=> (pos? n)
        (and (<= 0 (* 0 0)) (< (* 0 0) (* n n))))))

(graph counting
  {:states {:value Nat}
   :edges {:value {[walk] #{:value}}}})
