(ns writ.spec-demo.sort-every-spec
  "A law that passes a fn literal to every?."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.sort)

(ann insert [Nat (List Nat) -> (List Nat)])
(ann insert [Nat Sorted -> Sorted])
(ann isort [Unsorted -> Sorted])

(refine Sorted [xs (List Nat)] (or (empty? xs) (apply <= xs)))

(refine Unsorted (List Nat))

(graph {:name sorting})

(law every-prefix-starts-low
  (forall [xs (List Nat)]
    (every? #(<= (first (isort xs)) %) xs)))
