(ns writ.spec-demo.total-spec
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.total)

(ann total [Items -> Number])
(ann size [Items -> Number])
(ann total-by-reduce [Items -> Number])

(refine Items (List Nat))
(refine Number Nat)

(graph {:name summing})

(law total-of-two (forall [a Nat, b Nat] (= (+ a b) (total (list a b)))))
(law total-sums (forall [xs (List Nat)] (= (total xs) (apply + xs))))
(law size-counts (forall [xs (List Nat)] (= (size xs) (count xs))))
(law reduce-sums (forall [xs (List Nat)] (= (total-by-reduce xs) (apply + xs))))
(law reduce-appends
  (forall [xs (List Nat), ys (List Nat)]
    (= (total-by-reduce (concat xs ys)) (+ (total-by-reduce xs) (total-by-reduce ys)))))
