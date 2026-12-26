(ns writ.spec-demo.wallet-spec
  "The workflow's contract on the purse component: each call of spend
  must meet its :requires (a positive amount).  Its graph pays one out
  of a funded purse, which leaves a purse spend takes."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.wallet {:test false :uses [writ.spec-demo.purse-spec]})

(refine Funded [p Int] (<= 1 p 1000))
(refine Paid [p Int] (<= 0 p 999))

(ann pay-one [Funded -> Paid])
(ann pay [Int Nat -> Int])

(graph {:name paying})

(law paying-one-takes-one
  (forall [p Int] (=> (<= 1 p) (= (dec p) (pay-one p)))))
