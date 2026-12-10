(ns writ.spec-demo.seqy-spec
  "Two false laws the prover must not prove."
  (:require [writ.spec :refer [spec ann graph law refine]]))

(spec writ.spec-demo.seqy)

(ann head-or [Xs -> X])
(ann second-or [Xs -> X])
(ann pick [(List String) -> Nat])

(refine X Any)
(refine Xs (List Nat))

(graph seqy {})

(law head-and-second-agree-on-nil
  (forall [xs (List Nat)] (= (nil? (head-or xs)) (nil? (second-or xs)))))

(law always-picks-one (forall [xs (List String)] (= 1 (pick xs))))
