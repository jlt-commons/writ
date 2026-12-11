(ns writ.spec-demo.loop-lemma-mixed-spec
  "A loop-spec'd fn that also calls itself: decreases-via hints both its
  self-call's law and its loop's."
  (:require [writ.spec :refer [spec ann loop-spec law]]))

(spec writ.spec-demo.loop-lemma-mixed {:test false})

(ann rounds [Nat -> Nat]
  {:decreases [n]})

(loop-spec rounds [i]
  {:decreases [(- n i)]})

(law rounds-zero
  (forall [n Nat] (= (rounds n) 0)))
