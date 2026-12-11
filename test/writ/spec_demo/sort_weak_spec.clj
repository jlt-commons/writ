(ns writ.spec-demo.sort-weak-spec
  "A spec that states only that the output is ordered."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.sort)

(ann insert [Nat (List Nat) -> (List Nat)])
(ann insert [Nat Sorted -> Sorted])
(ann isort [Unsorted -> Sorted])

(refine Sorted [xs (List Nat)] (or (empty? xs) (apply <= xs)))

(refine Unsorted (List Nat))

(graph {:name sorting})

(law sorted (forall [xs (List Nat)] (apply <= 0 (isort xs))))
