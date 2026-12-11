(ns writ.spec-demo.loop-recur-macro-spec
  (:require [writ.spec :refer [spec ann graph refine]]))

(spec writ.spec-demo.loop-recur-macro {:test false})

(ann spin [Value -> Value])
(refine Value Int)

(graph {:name g})
