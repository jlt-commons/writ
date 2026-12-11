(ns writ.spec-demo.sort-unproved-spec
  "The sort's contract at the default level, with one law that demands
  proof the prover cannot give."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.sort)

(ann insert [Nat (List Nat) -> (List Nat)])
(ann insert [Nat Sorted -> Sorted])
(ann isort [Unsorted -> Sorted])

(defn ascending? [xs]
  (or (empty? xs) (apply <= xs)))

(refine Sorted [xs (List Nat)] (ascending? xs))

(refine Unsorted (List Nat))

(graph {:name sorting})

(defn occurrences [x xs]
  (count (filter #(= x %) xs)))

(law sorted (forall [xs (List Nat)] (ascending? (isort xs))))
(law permutation (forall [x Nat, xs (List Nat)]
                   (= (occurrences x (isort xs)) (occurrences x xs))))

(law smallest-first
  {:require :proved}
  (forall [xs (List Nat)]
    (=> (seq xs) (= (first (isort xs)) (apply min xs)))))
