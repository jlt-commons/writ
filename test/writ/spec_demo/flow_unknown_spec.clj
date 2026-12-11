(ns writ.spec-demo.flow-unknown-spec
  "Flows that name what the target does not have."
  (:require [writ.spec :refer [spec ann law graph refine calls]]))

(spec writ.spec-demo.pipeline)

(ann normalize [String -> String])
(ann respond   [String -> (Tuple Keyword String)])
(ann handle [Raw -> Response])

(refine Raw String)
(refine Response (Tuple Keyword String))

(graph {:name request})

(calls handle [s] [s sanitize respond])
(calls handle [s t] [s normalize])

(law answers (forall [s String] (keyword? (first (handle s)))))
