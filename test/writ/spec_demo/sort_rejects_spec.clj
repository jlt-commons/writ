(ns writ.spec-demo.sort-rejects-spec
  "The full sort spec, which tells both wrong sorts apart."
  (:require [writ.spec :refer [spec ann law graph refine rejects]]))

(spec writ.spec-demo.sort {:test false})

(ann insert [Nat (List Nat) -> (List Nat)])
(ann insert [Nat Sorted -> Sorted])
(ann isort [Unsorted -> Sorted])

(defn ascending? [xs] (or (empty? xs) (apply <= xs)))
(defn occurrences [x xs] (count (filter #(= x %) xs)))

(refine Sorted [xs (List Nat)] (ascending? xs))

(refine Unsorted (List Nat))

(graph {:name sorting})

(law permutation (forall [x Nat, xs (List Nat)]
                   (= (occurrences x (isort xs)) (occurrences x xs))))
(law insert-adds (forall [x Nat, xs (List Nat)]
                   (= (occurrences x (insert x xs)) (inc (occurrences x xs)))))

(rejects isort (fn [xs] (sort (distinct xs))))
(rejects isort (fn [xs] (let [d (sort (distinct xs))]
                          (concat d (repeat (- (count xs) (count d)) (if (seq xs) (apply max xs) 0))))))
