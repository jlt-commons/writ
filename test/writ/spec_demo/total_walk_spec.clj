(ns writ.spec-demo.total-walk-spec
  (:require [writ.spec :refer [spec ann law]]))

(spec writ.spec-demo.total-walk {:test false :require :proved})

(ann total-of [(List Nat) -> Nat])
(ann twice    [Nat -> Nat])

(law twice-is-a-sum (forall [n Nat] (= (twice n) (+ n n))))
(law total-of-adds-the-head
  (forall [x Nat, xs (List Nat)] (= (total-of (cons x xs)) (+ x (total-of xs)))))
