(ns writ.spec-demo.lazy-vars-mc-spec
  "The model check of a target this namespace does not require: the search loads it, and
  must find its vars after it has."
  (:require [writ.spec :refer [spec graph vars ann model-check]]))

(spec writ.spec-demo.lazy-vars
  {:in  {:n (Or 0 1)}
   :out {:done Int}
   :entry run})

(graph
  start {:ok bump}
  bump  {:ok :done})

(vars {hits Nat})

(ann start [{:n Int} -> Any])
(ann bump [Int -> Any])

(model-check {})
