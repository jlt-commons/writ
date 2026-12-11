(ns writ.spec-demo.spiral-runs-spec
  "Patterns over spiral, whose odd counts circle for ever: leads-to is
  inconclusive on a run cut off at :depth, and never is broken by one
  that climbs too high before it is cut off."
  (:require [writ.spec :refer [spec graph never leads-to]]))

(spec writ.spec-demo.spiral
  {:in    {:n Int}
   :out   {:down Any}
   :depth 50
   :test  false})

(graph
  launch {:ok circle}
  circle {:again circle, :landed :down})

(leads-to circle :down)
(never (circle (fn [s] (> (:n s) 40))))
