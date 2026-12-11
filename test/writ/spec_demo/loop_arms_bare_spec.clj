(ns writ.spec-demo.loop-arms-bare-spec
  "The branching loop with no loop-spec: its measure i is read off the
  guard and certified at both recurs."
  (:require [writ.spec :refer [spec ann law]]))

(spec writ.spec-demo.loop-arms {:test false})

(ann pairs [Nat -> Nat])

(law pairs-halves
  (forall [n Nat] (= (pairs n) (quot (inc n) 2))))
