(ns writ.spec-demo.flow-spec
  "A graph from a plain type into a refinement: the sorted state says what
  makes a list sorted, so the edge into it is the sort's law."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.sort)

(ann insert [Nat (List Nat) -> (List Nat)])
(ann isort [Unsorted -> Sorted])

(defn occurrences [x xs] (count (filter #(= x %) xs)))
(defn ascending? [xs] (or (empty? xs) (apply <= xs)))

(refine Sorted [xs (List Nat)] (ascending? xs))

(refine Unsorted (List Nat))

(graph {:name sorting})

(law permutation (forall [x Nat, xs (List Nat)] (= (occurrences x (isort xs)) (occurrences x xs))))
(law insert-keeps-sorted (forall [x Nat, xs (List Nat)] (=> (ascending? xs) (ascending? (insert x xs)))))
(law insert-adds (forall [x Nat, xs (List Nat)] (= (occurrences x (insert x xs)) (inc (occurrences x xs)))))
