(ns writ.spec-demo.spiral-spec
  "A graph with a loop that changes what it passes round, and that some
  runs never leave.  What reaches circle keeps the shape writ infers,
  {:n Int}, so the loop's root is circle: its laws range over that, and
  spiral:circle#loop shows the loop keeps it."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.spiral
  {:in    {:n Int}
   :out   {:down Any}
   :depth 50
   :test  false})

(graph
  launch {:ok circle}
  circle {:again circle, :landed :down})
