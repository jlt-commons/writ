(ns writ.spec-demo.auth-strict-spec
  "The component held to a law it breaks: a charge takes a fee. A spec
  built on it builds on a component that fails its own check."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.auth {:test false})

(refine Session [s {:user String, :authed Bool}] true)

(ann login [Creds String String -> Session])
(ann authed? [Session -> Bool])
(ann charge [Session Nat -> Paid]
  {:requires (fn [s amount] (authed? s))})

(refine Creds (Map String String))
(refine Paid Nat)

(graph auth {})

(law a-charge-takes-a-fee
  (forall [s Session, amount Nat] (=> (authed? s) (= (inc amount) (charge s amount)))))
