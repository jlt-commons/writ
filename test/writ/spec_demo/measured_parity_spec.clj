(ns writ.spec-demo.measured-parity-spec
  (:require [writ.spec :refer [spec ann graph law]]))

(spec writ.spec-demo.measured-parity {:test false})

(ann walk [Nat Nat -> Int]
  {:requires (fn [total offset] (<= (* 2 offset) total))
   :decreases [(- n (* 2 i))]})

(graph parity
  {:states {:n Nat, :answer Int}
   :edges {:n {[walk Nat] #{:answer}}}})

(law parity
  (forall [n Nat, i Nat]
    (=> (<= (* 2 i) n)
        (= (walk n i) (mod n 2)))))
