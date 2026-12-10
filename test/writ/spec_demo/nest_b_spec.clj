(ns writ.spec-demo.nest-b-spec
  "A spec that contains nest-a, which contains it back."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.nest-b {:in {:n Nat} :out {:done Any}})

(graph
  start              {:ok writ.spec-demo.nest-a}
  writ.spec-demo.nest-a {:done :done})
