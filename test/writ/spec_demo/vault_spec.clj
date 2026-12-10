(ns writ.spec-demo.vault-spec
  "Who may take each step: a step anyone else tries is refused, and the
  vault stays as it was."
  (:require [writ.spec :refer [spec ann refine graph law]]))

(spec writ.spec-demo.vault)

(refine Role [r Keyword] (contains? #{:owner :clerk :guest} r))
(refine User [u {:id Nat, :role Role}] true)
(refine Open   [v (Tuple Keyword Nat)] (= :Open (first v)))
(refine Closed [v (Tuple Keyword Nat)] (= :Closed (first v)))

(ann deposit [Open User Nat -> Open]
  {:by #{:clerk :owner}})
(ann close [Open User -> Closed]
  {:by #{:owner}})

(graph vault
  {:actors {:type User, :role :role}
   :final [Closed]
   :start [Open [:Open 0]]})

(law a-deposit-adds-the-amount
  (forall [v Open, u User, n Nat]
    (=> (not= :guest (:role u)) (= (+ n (second v)) (second (deposit v u n))))))

(law a-closed-vault-holds-nothing
  (forall [v Open, u User] (=> (= :owner (:role u)) (= 0 (second (close v u))))))
