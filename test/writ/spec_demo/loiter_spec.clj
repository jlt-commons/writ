(ns writ.spec-demo.loiter-spec
  "orbit's spec over private steps: a loop that passes on its input."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.loiter
  {:in    {:n Int}
   :out   {:down Any}
   :depth 50
   :test  false})

(graph
  launch {:ok circle}
  circle {:again circle, :landed :down})
