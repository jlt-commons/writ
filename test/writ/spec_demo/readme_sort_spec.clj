(ns writ.spec-demo.readme-sort-spec
  "The README's sort spec, word for word but for the target: its steps
  carry `sorted` and `insert-keeps-sorted`, and both are proved."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.sort {:require :proved})

(ann insert [Nat (List Nat) -> (List Nat)])
(ann isort  [Unsorted -> Sorted])

;; insert works on any list, and keeps a sorted one sorted: that is a step
(ann insert [Nat Sorted -> Sorted])

(defn ascending? [xs]
  (or (empty? xs) (apply <= xs)))

;; the problem's states: a list goes in, a sorted list comes out
(refine Unsorted (List Nat))
(refine Sorted [xs (List Nat)] (ascending? xs))

(graph {:name sorting})

(defn occurrences [x xs]
  (count (filter #(= x %) xs)))

;; the anns already say a sort puts its input in order; it also
;; keeps every element, duplicates included
(law permutation (forall [x Nat, xs (List Nat)]
                   (= (occurrences x (isort xs)) (occurrences x xs))))

;; and insert adds exactly one x
(law insert-adds (forall [x Nat, xs (List Nat)]
                   (= (occurrences x (insert x xs)) (inc (occurrences x xs)))))
