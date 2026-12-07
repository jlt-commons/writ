(ns writ.spec-demo.loop-double-spec
  (:require [writ.spec :refer [spec ann]]))

(spec writ.spec-demo.loop-double {:test false})

(ann spin [Int -> Int])
