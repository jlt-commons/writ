(ns writ.spec-demo.arities-ensures-spec
  "A contract on one arity of a multi-arity fn: what clamp's short arity
  returns lies in its default band."
  (:require [writ.spec :refer [spec ann law graph]]))

(spec writ.spec-demo.arities {:test false})

(ann clamp [Int Int Int -> Int])
(ann clamp [Int -> Int] {:ensures (fn [x r] (and (<= 0 r) (<= r 10)))})
(ann total [(List Int) -> Int])
(ann total [(List Int) Int -> Int])

(graph summing {:states {:ints (List Int), :sum Int} :edges {}})

(law clamp-defaults-to-a-band
  (forall [x Int] (= (clamp x) (clamp x 0 10))))

(law clamp-stays-in-range
  (forall [x Int, lo Int, hi Int] (=> (<= lo hi) (and (<= lo (clamp x lo hi)) (<= (clamp x lo hi) hi)))))

(law clamp-keeps-a-value-in-range
  (forall [x Int, lo Int, hi Int] (=> (and (<= lo x) (<= x hi)) (= x (clamp x lo hi)))))

(law total-starts-at-zero
  (forall [xs (List Int)] (= (total xs) (total xs 0))))

(law total-adds-the-head
  (forall [x Int, xs (List Int), acc Int] (= (total (cons x xs) acc) (total xs (+ acc x)))))

(law total-of-nothing-is-the-accumulator
  (forall [acc Int] (= acc (total () acc))))
