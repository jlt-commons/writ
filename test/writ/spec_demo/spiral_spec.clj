(ns writ.spec-demo.spiral-spec
  "A graph with a loop that changes what it passes round, and that some
  runs never leave."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.spiral
  {:in    {:n Int}
   :out   {:down Any}
   :depth 50
   :test  false})

(graph
  launch {:ok circle}
  circle {:again circle, :landed :down})
