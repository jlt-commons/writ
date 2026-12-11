(ns writ.spec-demo.shop-on-strict-spec
  "The workflow built on a component that fails its own spec."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.shop {:test false :uses [writ.spec-demo.auth-strict-spec]})

(ann checkout [Accounts String String Nat -> Paid])

(refine Accounts (Map String String))
(refine Paid Nat)

(graph {:name shopping})

(law a-wrong-password-pays-nothing
  (forall [accounts (Map String String), user String, password String, total Nat]
    (=> (not= password (get accounts user)) (= 0 (checkout accounts user password total)))))
