(ns writ.spec-demo.drift-spec
  "A graph with a loop that changes what it passes round in a way writ
  cannot read, so no type of what reaches circle is known: its laws walk
  runs, and some runs never leave the loop."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.drift
  {:in    {:n Int}
   :out   {:down Any}
   :depth 50
   :test  false})

(graph
  launch {:ok circle}
  circle {:again circle, :landed :down})
