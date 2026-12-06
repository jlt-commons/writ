(ns writ.spec-demo.loop-initializer-macro-spec
  (:require [writ.spec :refer [spec ann loop-spec]]))

(spec writ.spec-demo.loop-initializer-macro {:test false})

(ann count-to [Any -> Any])

(loop-spec count-to [i hidden]
  {:invariant (fn [i hidden] true)
   :decreases [(- 1 i)]})
