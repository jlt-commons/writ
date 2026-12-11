(ns writ.spec-demo.loop-lemma-spin-spec
  (:require [writ.spec :refer [spec ann loop-spec assume]]))

(spec writ.spec-demo.loop-lemma-spin {:test false})

(ann steps [Nat -> Nat])

(loop-spec steps [i k]
  {:decreases [(* i i)]})

(assume square-shrinks
  (forall [i Nat]
    (=> (pos? i)
        (and (<= 0 (* (dec i) (dec i)))
             (< (* (dec i) (dec i)) (* i i))))))
