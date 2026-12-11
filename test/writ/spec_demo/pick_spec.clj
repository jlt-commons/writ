(ns writ.spec-demo.pick-spec
  (:require [writ.spec :refer [spec ann graph law refine]]))

(spec writ.spec-demo.pick {:test false})

(ann pick [B -> S])

(refine B Bool)
(refine S String)

(graph {:name picking})

(law true-picks-one (forall [b Bool] (=> b (= "one" (pick b)))))
