(ns writ.spec-demo.quint-kettle-spec
  "quint's kettle.qnt: `hot = eventually(kettle == HundredDegrees)` with no fairness.  No
  action ever heats the kettle to a hundred degrees, and a behaviour may stutter, so
  Veil's checker finds the lasso of kettle_lasso.out: on, off, then cooling forever.
  `init` is a step of writ's graph, where quint's init is no step: its weak fairness
  makes it run, as quint's init always does."
  (:require [writ.spec :refer [spec graph on fair temporal]]
            [writ.spec-demo.quint-kettle :as k]))

(spec writ.spec-demo.quint-kettle
  "A kettle that is turned on and off."
  {:in {} :out {}})

(graph
  init   {:ready kettle}
  kettle {:turn-on kettle, :turn-off kettle})

(on kettle
  {:turn-on  {:when (fn [s] (k/can-turn-on? s)) :by (fn [s] (k/turn-on s))}
   :turn-off {:when (fn [s] (k/can-turn-off? s)) :by (fn [s] (k/turn-off s))}})

(fair :weak init)

(temporal hot (eventually (fn [s] (k/hot? s))))
