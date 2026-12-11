(ns writ.spec-demo.sort-sets-spec
  "A sort spec that compares only the sets of elements, so it cannot tell
  a sort that drops duplicates from one that keeps them."
  (:require [writ.spec :refer [spec ann law graph refine rejects]]))

(spec writ.spec-demo.sort {:test false})

(ann insert [Nat (List Nat) -> (List Nat)])
(ann insert [Nat Sorted -> Sorted])
(ann isort [Unsorted -> Sorted])

(defn ascending? [xs] (or (empty? xs) (apply <= xs)))

(refine Sorted [xs (List Nat)] (ascending? xs))

(refine Unsorted (List Nat))

(graph {:name sorting})

(law same-elements (forall [xs (List Nat)] (= (set (isort xs)) (set xs))))
(law same-length (forall [xs (List Nat)] (= (count (isort xs)) (count xs))))
(law insert-adds-x (forall [x Nat, xs (List Nat)] (some #{x} (insert x xs))))
(law insert-grows (forall [x Nat, xs (List Nat)] (= (count (insert x xs)) (inc (count xs)))))

;; a sort that drops duplicates is not what was asked for
(rejects isort (fn [xs] (sort (distinct xs))))
;; nor one that pads the dropped duplicates back with the largest value
(rejects isort (fn [xs] (let [d (sort (distinct xs))]
                          (concat d (repeat (- (count xs) (count d)) (if (seq xs) (apply max xs) 0))))))
