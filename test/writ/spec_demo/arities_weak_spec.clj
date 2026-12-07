(ns writ.spec-demo.arities-weak-spec
  "Laws that tie clamp's short arity to its long one, and say nothing of
  what the long one does: a stand-in for it alone survives them."
  (:require [writ.spec :refer [spec ann law graph]]))

(spec writ.spec-demo.arities {:test false})

(ann clamp [Int Int Int -> Int])
(ann clamp [Int -> Int])
(ann total [(List Int) -> Int])
(ann total [(List Int) Int -> Int])

(graph summing {:states {:ints (List Int), :sum Int} :edges {}})

(law clamp-defaults-to-a-band
  (forall [x Int] (= (clamp x) (clamp x 0 10))))

(law total-starts-at-zero
  (forall [xs (List Int)] (= (total xs) (total xs 0))))
