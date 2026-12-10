(ns writ.spec-demo.account-spec
  "An account's graph with a guarded edge: a withdrawal is taken only
  when the account holds the amount, and otherwise leaves it as it was."
  (:require [writ.spec :refer [spec ann refine graph law question]]
            [writ.spec-demo.account :refer [withdraw close]]))

(spec writ.spec-demo.account)

(ann withdraw [Open Nat -> Open]
  {:when (fn [a amt] (<= amt (second a)))})
(ann close [Open -> Closed])

(refine Open   [a (Tuple Keyword Int)] (and (= :Open (first a)) (<= 0 (second a))))
(refine Closed [a (Tuple Keyword Int)] (and (= :Closed (first a)) (zero? (second a))))

(graph account
  {:final [Closed]
   :runs 30
   :start [Open [:Open 10]]})

(law withdraw-pays-out
  (forall [a Open, amt Nat]
    (=> (<= amt (second a)) (= (second (withdraw a amt)) (- (second a) amt)))))

