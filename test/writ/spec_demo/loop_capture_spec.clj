(ns writ.spec-demo.loop-capture-spec
  (:require [writ.spec :refer [spec ann loop-spec]]))

(spec writ.spec-demo.loop-capture {:test false})

(ann count-to [Nat -> Nat])

(loop-spec count-to [i sum]
  {:invariant (fn [i sum]
                (and (<= 0 i loop-param%0) (= sum i)))
   :decreases [(- 100 i)]})
