(ns writ.spec-demo.loop-macro-spec
  (:require [writ.spec :refer [spec ann loop-spec]]))

(spec writ.spec-demo.loop-macro {:test false})

(ann count-to [Any -> Any])

(loop-spec count-to [i]
  {:invariant (fn [i] true)
   :decreases [(- 1 i)]})
