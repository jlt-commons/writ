(ns writ.spec-demo.termination-duplicate-spec
  (:require [writ.spec :refer [spec ann graph law]]))

(spec writ.spec-demo.termination-square {:test false})

(ann walk [Nat -> Nat]
  {:decreases [(* n n)]
   :ensures (fn [n r] (= r 0))})

(law walk:decreases:1
  {:require :tested :because "this user law must not rename the generated obligation"}
  (forall [n Nat] (= (walk n) 0)))

(graph counting
  {:states {:value Nat}
   :edges {:value {[walk] #{:value}}}})
