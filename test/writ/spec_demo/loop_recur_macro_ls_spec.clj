(ns writ.spec-demo.loop-recur-macro-ls-spec
  (:require [writ.spec :refer [spec ann loop-spec graph refine]]))

(spec writ.spec-demo.loop-recur-macro {:test false})

(ann spin [Value -> Value])
(loop-spec spin [i] {:invariant (fn [i] true) :decreases [(- n i)]})
(refine Value Int)

(graph {:name g})
