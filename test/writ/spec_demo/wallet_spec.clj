(ns writ.spec-demo.wallet-spec
  "The workflow's contract on the purse component: each call of spend
  must meet its :requires (a positive amount)."
  (:require [writ.spec :refer [spec ann law graph]]))

(spec writ.spec-demo.wallet {:test false :uses [writ.spec-demo.purse-spec]})

(ann pay-one [Int -> Int])
(ann pay [Int Nat -> Int])

(graph paying {:states {:purse Int} :edges {:purse {[pay-one] #{:purse}}}})

(law paying-one-takes-one
  (forall [p Int] (=> (<= 1 p) (= (dec p) (pay-one p)))))
