(ns writ.spec-demo.vacuous-hypothesis-spec
  "A law whose hypothesis no input meets: true of every input, so it tests nothing, and
  writ does not count it proved."
  (:require [writ.spec :refer [spec ann law]]))

(spec writ.spec-demo.shapes)

(ann bucket [Int -> (Tuple Keyword Int)])

(law low-and-high (forall [n Int] (=> (and (neg? n) (pos? n)) (= :low (first (bucket n))))))
