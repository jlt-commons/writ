(ns writ.spec-demo.measured-upto-spec
  "upto with its measure: the gap between i and n, which the :requires
  keeps from going below zero."
  (:require [writ.spec :refer [spec ann law]]))

(spec writ.spec-demo.measured-upto {:test false})

(ann upto [Nat Nat -> Nat]
  {:requires (fn [n i] (<= i n))
   :decreases [(- n i)]})

(law counts-the-gap
  (forall [n Nat, i Nat] (=> (<= i n) (= (upto n i) (- n i)))))
