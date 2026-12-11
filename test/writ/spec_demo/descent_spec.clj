(ns writ.spec-demo.descent-spec
  "Patterns over a graph with a loop that changes what it passes round:
  their laws walk runs from :in, and a run cut off before a pattern is
  decided is inconclusive."
  (:require [writ.spec :refer [spec graph never leads-to]]))

(spec writ.spec-demo.descent
  {:in  {:n Int}
   :out {:down Any}})

(graph
  launch {:ok circle}
  circle {:again circle, :landed :down})

(leads-to circle :down)
(never (circle (fn [s] (neg? (:n s)))))
