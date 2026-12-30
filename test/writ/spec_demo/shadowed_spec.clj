(ns writ.spec-demo.shadowed-spec
  (:require [writ.spec :refer [spec ann law]]
            [writ.spec-demo.shadowed-target :refer [quadruple]]))

(spec writ.spec-demo.shadowed-target)

(ann quadruple [Int -> Int])

;; false at one x in a million, which the trials do not draw
(law four-times (forall [x Int] (= (quadruple x) (* 4 x))))
