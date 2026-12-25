(ns writ.spec-demo.measured-bounce-wrong-spec
  "A conditional measure that does not decrease: above n it is i, which
  is more than (- n i) where a climb from below reaches n."
  (:require [writ.spec :refer [spec ann graph law]]))

(spec writ.spec-demo.measured-bounce {:test false})

(ann bounce [Nat Int -> Int]
  {:decreases (cond (< i n) [(- n i)]
                    :else   [i])})

(graph {:name bounce})

(law reaches-n
  (forall [n Nat, i Int]
    (= (bounce n i) n)))
