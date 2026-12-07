(ns writ.spec-demo.loop-recur-macro-spec
  (:require [writ.spec :refer [spec ann graph]]))

(spec writ.spec-demo.loop-recur-macro {:test false})

(ann spin [Int -> Int])
(graph g {:states {:value Int} :edges {:value {[spin] #{:value}}}})
