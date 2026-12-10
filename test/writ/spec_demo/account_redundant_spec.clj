(ns writ.spec-demo.account-redundant-spec
  "A guard with a clause that never fails on its own: an amount of type
  Nat is never negative, so (<= 0 amt) says nothing the type does not."
  (:require [writ.spec :refer [spec ann refine graph law question]]
            [writ.spec-demo.account :refer [withdraw close]]))

(spec writ.spec-demo.account)

(ann withdraw [Open Nat -> Open]
  {:when (fn [a amt] (and (<= amt (second a)) (<= 0 amt)))})
(ann close [Open -> Closed])

(refine Open   [a (Tuple Keyword Int)] (and (= :Open (first a)) (<= 0 (second a))))
(refine Closed [a (Tuple Keyword Int)] (and (= :Closed (first a)) (zero? (second a))))

(graph account
  {:final [Closed]
   :start [Open [:Open 10]]})

(law withdraw-pays-out
  (forall [a Open, amt Nat]
    (=> (<= amt (second a)) (= (second (withdraw a amt)) (- (second a) amt)))))

