(ns writ.spec-demo.loop-lemma-spec
  (:require [writ.spec :refer [spec ann loop-spec law assume]]))

(spec writ.spec-demo.loop-lemma {:test false})

(ann steps [Nat -> Nat]
  {:ensures (fn [n r] (<= 0 r))})

;; (* i i) is outside the linear fragment the loop solver certifies, so
;; its decrease is the law steps:loop-decreases:1, which needs a lemma
(loop-spec steps [i k]
  {:decreases [(* i i)]})

(law steps-counts
  (forall [n Nat] (= (steps n) n)))

;; nonlinear arithmetic the prover cannot do on its own
(assume square-shrinks
  (forall [i Nat]
    (=> (pos? i)
        (and (<= 0 (* (dec i) (dec i)))
             (< (* (dec i) (dec i)) (* i i))))))
