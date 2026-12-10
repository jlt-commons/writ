(ns writ.spec-demo.orbit-spec
  "A graph with a loop that some runs never leave."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.orbit
  {:in    {:n Int}
   :out   {:down Any}
   :depth 50
   :test  false})

(graph
  launch {:ok circle}
  circle {:again circle, :landed :down})
