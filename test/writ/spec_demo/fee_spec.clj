(ns writ.spec-demo.fee-spec
  "A spec whose law says what a small order costs and nothing else: the
  code's test on large orders only ever goes one way."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.fee {:test false})

(ann fee [N -> N])

(refine N Nat)

(graph {:name fees})

(law a-small-order-is-free (forall [n Nat] (=> (<= n 100) (= 0 (fee n)))))

(ann floor-fee [N -> N])

(law a-small-order-pays-the-floor (forall [n Nat] (=> (<= n 100) (= 10 (floor-fee n)))))
