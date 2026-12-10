(ns writ.spec-demo.measured-upto-bare-spec
  "upto with no measure: its guard, not=, says nothing about which way i
  goes, so writ reads no measure off it."
  (:require [writ.spec :refer [spec ann law]]))

(spec writ.spec-demo.measured-upto {:test false})

(ann upto [Nat Nat -> Nat]
  {:requires (fn [n i] (<= i n))})

(law counts-the-gap
  (forall [n Nat, i Nat] (=> (<= i n) (= (upto n i) (- n i)))))
