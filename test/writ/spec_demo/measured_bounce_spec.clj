(ns writ.spec-demo.measured-bounce-spec
  "A conditional measure: the distance to n, one measure below n and
  another above it."
  (:require [writ.spec :refer [spec ann graph law]]))

(spec writ.spec-demo.measured-bounce {:test false})

(ann bounce [Nat Int -> Int]
  {:decreases (cond (< i n) [(- n i)]
                    :else   [(- i n)])})

(graph {:name bounce})

(law reaches-n
  (forall [n Nat, i Int]
    (= (bounce n i) n)))
