(ns writ.spec-demo.loop-stride-spec
  (:require [writ.spec :refer [spec ann]]))

;; no loop-spec: the loop terminates by a measure read off its guard
(spec writ.spec-demo.loop-stride {:test false})

(ann sum-evens [Nat -> Nat])

