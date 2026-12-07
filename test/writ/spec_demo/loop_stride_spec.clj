(ns writ.spec-demo.loop-stride-spec
  (:require [writ.spec :refer [spec ann graph]]))

;; no loop-spec: the loop terminates by a measure read off its guard
(spec writ.spec-demo.loop-stride {:test false})

(ann sum-evens [Nat -> Nat])

(graph summing
  {:states {:value Nat}
   :edges {:value {[sum-evens] #{:value}}}})
