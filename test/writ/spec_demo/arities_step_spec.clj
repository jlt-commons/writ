(ns writ.spec-demo.arities-step-spec
  "One arity of a multi-arity fn as a step of the state graph: clamp's
  short arity keeps a value in the band."
  (:require [writ.spec :refer [spec ann law refine]]))

(spec writ.spec-demo.arities {:test false})

(refine Band [x Int] (and (<= 0 x) (<= x 10)))

(ann clamp [Int Int Int -> Int])
(ann clamp [Band -> Band])
(ann total [(List Int) -> Int])
(ann total [(List Int) Int -> Int])

(law clamp-defaults-to-a-band
  (forall [x Band] (= (clamp x) (clamp x 0 10))))

(law clamp-keeps-a-value-in-range
  (forall [x Int, lo Int, hi Int] (=> (and (<= lo x) (<= x hi)) (= x (clamp x lo hi)))))

(law total-starts-at-zero
  (forall [xs (List Int)] (= (total xs) (total xs 0))))

(law total-adds-the-head
  (forall [x Int, xs (List Int), acc Int] (= (total (cons x xs) acc) (total xs (+ acc x)))))

(law total-of-nothing-is-the-accumulator
  (forall [acc Int] (= acc (total () acc))))
