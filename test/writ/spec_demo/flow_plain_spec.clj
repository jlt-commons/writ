(ns writ.spec-demo.flow-plain-spec
  "A graph whose two states are the same plain type: nothing tells a
  sorted list from an unsorted one."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.sort)

(ann insert [Nat (List Nat) -> (List Nat)])
(ann isort [Unsorted -> Sorted])

(refine Sorted (List Nat))
(refine Unsorted (List Nat))

(graph {:name sorting})

(defn occurrences [x xs] (count (filter #(= x %) xs)))
(defn ascending? [xs] (or (empty? xs) (apply <= xs)))

(law sorted (forall [xs (List Nat)] (ascending? (isort xs))))
(law permutation (forall [x Nat, xs (List Nat)] (= (occurrences x (isort xs)) (occurrences x xs))))
(law insert-keeps-sorted (forall [x Nat, xs (List Nat)] (=> (ascending? xs) (ascending? (insert x xs)))))
(law insert-adds (forall [x Nat, xs (List Nat)] (= (occurrences x (insert x xs)) (inc (occurrences x xs)))))
