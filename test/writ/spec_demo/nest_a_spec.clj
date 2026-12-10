(ns writ.spec-demo.nest-a-spec
  "A spec that contains nest-b, which contains it back."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.nest-a {:in {:n Nat} :out {:done Any}})

(graph
  start              {:ok writ.spec-demo.nest-b}
  writ.spec-demo.nest-b {:done :done})
