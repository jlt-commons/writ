(ns writ.spec-demo.acct-lit-field-spec
  "Literal types: a status is one of two keywords, and an open account a
  record whose :status is the keyword :open."
  (:require [writ.spec :refer [spec ann law refine]]))

(spec writ.spec-demo.acct-lit-field)

(refine Status (Or :open :overdrawn))
(refine Open [a {:status :open, :fee Nat}] (zero? (:fee a)))
(refine Closed {:status :closed, :fee Nat})

(ann status [Int -> Status])
(ann close [Open -> Closed])

(law overdrawn-when-negative
  (forall [b Int] (= (neg? b) (= :overdrawn (status b)))))

(law close-keeps-the-fee
  (forall [a Open] (= (:fee a) (:fee (close a)))))
