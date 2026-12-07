(ns writ.spec-demo.arities-spec
  "Fns of more than one arity, each arity signed."
  (:require [writ.spec :refer [spec ann law graph]]))

(spec writ.spec-demo.arities {:test false})

(ann clamp [Int Int Int -> Int])
(ann clamp [Int -> Int])
(ann total [(List Int) -> Int])
(ann total [(List Int) Int -> Int])

(graph summing {:states {:ints (List Int), :sum Int} :edges {}})

(law clamp-defaults-to-a-band
  (forall [x Int] (= (clamp x) (clamp x 0 10))))

(law clamp-stays-in-range
  (forall [x Int, lo Int, hi Int] (=> (<= lo hi) (and (<= lo (clamp x lo hi)) (<= (clamp x lo hi) hi)))))

(law total-starts-at-zero
  (forall [xs (List Int)] (= (total xs) (total xs 0))))

(law total-adds-the-head
  (forall [x Int, xs (List Int), acc Int] (= (total (cons x xs) acc) (total xs (+ acc x)))))

(law clamp-keeps-a-value-in-range
  (forall [x Int, lo Int, hi Int] (=> (and (<= lo x) (<= x hi)) (= x (clamp x lo hi)))))

(law total-of-nothing-is-the-accumulator
  (forall [acc Int] (= acc (total () acc))))
