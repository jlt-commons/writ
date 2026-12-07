(ns writ.spec-demo.loop-ratio-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.loop-ratio {:test false})

(ann spin [Int -> Int])
