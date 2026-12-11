(ns writ.spec-demo.sort-let-spec
  "A law whose predicate binds a local with `let`."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.sort)

(ann insert [Nat (List Nat) -> (List Nat)])
(ann insert [Nat Sorted -> Sorted])
(ann isort [Unsorted -> Sorted])

(refine Sorted [xs (List Nat)] (or (empty? xs) (apply <= xs)))

(refine Unsorted (List Nat))

(graph {:name sorting})

(law smallest-first
  (forall [xs (List Nat)]
    (=> (seq xs)
        (let [[a] (isort xs)] (= a (apply min xs))))))
