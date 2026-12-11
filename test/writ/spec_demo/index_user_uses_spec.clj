(ns writ.spec-demo.index-user-uses-spec
  (:require [writ.spec :refer [spec data ann law graph refine]]
            [writ.spec-demo.index-user :refer [find-k]]))

(spec writ.spec-demo.index-user {:uses [writ.spec-demo.index-spec writ.spec-demo.walk-spec]})

(data Scan (Take Nat) (None Nat))

(ann find-k [(Vec Any) Any -> Scan])

(refine R Scan)
(refine Xs (Vec Any))

(graph {:name finding})

(law a-find-is-a-match
  (forall [xs (Vec Any), k Any]
    (or (= :None (first (find-k xs k))) (= k (nth xs (second (find-k xs k)))))))

(law find-k-example (= (find-k [:a :b :a] :b) [:Take 1]))
