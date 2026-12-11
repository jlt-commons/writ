(ns writ.spec-demo.termination-count-spec
  (:require [writ.spec :refer [spec ann graph refine]]))

(spec writ.spec-demo.termination-count {:test false})

(ann walk-list [Items -> Done]
  {:decreases [(count xs)]
   :ensures (fn [xs r] (= r 0))})

(refine Done Nat)
(refine Items (List Nat))

(graph {:name counting})
