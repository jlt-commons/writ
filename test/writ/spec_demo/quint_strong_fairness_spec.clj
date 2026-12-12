(ns writ.spec-demo.quint-strong-fairness-spec
  "strongFairness.qnt: with weak fairness of step and strong fairness of the sensor the
  kettle reaches a hundred degrees, as the sensor is enabled infinitely often (each
  time it heats) though never continuously; with weak fairness alone it need not, as
  turn-off may win every time.  quint's step is the or of the kettle's events here."
  (:require [writ.spec :refer [spec graph on fair temporal]]
            [writ.spec-demo.quint-strong-fairness :as k]))

(spec writ.spec-demo.quint-strong-fairness
  "A kettle with a sensor."
  {:in {} :out {}})

(graph
  init   {:ready kettle}
  kettle {:turn-on kettle, :turn-off kettle, :sensor kettle, :stabilize kettle})

(on kettle
  {:turn-on   {:when (fn [s] (k/room? s)) :by (fn [s] (k/turn-on s))}
   :turn-off  {:when (fn [s] (k/heating? s)) :by (fn [s] (k/turn-off s))}
   :sensor    {:when (fn [s] (k/heating? s)) :by (fn [s] (k/sensor s))}
   :stabilize {:when (fn [s] (k/settling? s)) :by (fn [s] (k/stabilize s))}})

(fair :weak init)

(temporal eventually-hundred-degrees
  (eventually (fn [s] (k/hot? s)))
  :fair [[:weak (or :turn-on :turn-off :sensor :stabilize)] [:strong :sensor]])

(temporal eventually-hundred-degrees-weak-only
  (eventually (fn [s] (k/hot? s)))
  :fair [[:weak (or :turn-on :turn-off :sensor :stabilize)]])

(temporal eventually-hundred-degrees-weak-sensor
  (eventually (fn [s] (k/hot? s)))
  :fair [[:weak (or :turn-on :turn-off :sensor :stabilize)] [:weak :sensor]])
