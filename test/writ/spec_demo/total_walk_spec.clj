(ns writ.spec-demo.total-walk-spec
  (:require [writ.spec :refer [spec ann law graph]]))

(spec writ.spec-demo.total-walk {:test false :require :proved})

(ann total-of [(List Nat) -> Nat])
(ann twice    [Nat -> Nat])

(graph summing {:states {:list (List Nat), :sum Nat} :edges {}})

(law twice-is-a-sum (forall [n Nat] (= (twice n) (+ n n))))
(law total-of-adds-the-head
  (forall [x Nat, xs (List Nat)] (= (total-of (cons x xs)) (+ x (total-of xs)))))
