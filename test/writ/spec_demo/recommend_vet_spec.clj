(ns writ.spec-demo.recommend-vet-spec
  (:require [writ.spec :refer [spec ann law example recommends]]))

(spec writ.spec-demo.recommend-vet {:test false})

(ann walk [Nat -> Nat])

(defn drop-last* [xs]
  (if (seq xs) (vec (butlast xs)) nil))

(recommends drop-last* [xs]
  (seq xs))

(example walk [1] 1)

(law invalid-empty-recommendation
  (forall [n Nat]
    (= (walk n) (if (drop-last* []) n n))))
