(ns writ.spec-demo.loop-recur-macro-ls-spec
  (:require [writ.spec :refer [spec ann loop-spec graph]]))

(spec writ.spec-demo.loop-recur-macro {:test false})

(ann spin [Int -> Int])
(loop-spec spin [i] {:invariant (fn [i] true) :decreases [(- n i)]})
(graph g {:states {:value Int} :edges {:value {[spin] #{:value}}}})
