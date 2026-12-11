(ns writ.spec-demo.loop-lemma-weak-spec
  "loop-lemma's measure with a lemma that does not give its decrease."
  (:require [writ.spec :refer [spec ann loop-spec law assume]]))

(spec writ.spec-demo.loop-lemma {:test false})

(ann steps [Nat -> Nat])

(loop-spec steps [i k]
  {:decreases [(* i i)]})

(law steps-counts
  (forall [n Nat] (= (steps n) n)))

;; true, but only half of what the decrease needs
(assume square-nat
  (forall [i Nat]
    (=> (pos? i) (<= 0 (* (dec i) (dec i))))))
