(ns writ.spec-demo.quint-strong-fairness-spec
  "strongFairness.qnt: with weak fairness of step and strong fairness of the sensor the
  kettle reaches a hundred degrees, as the sensor is enabled infinitely often (each
  time it heats) though never continuously; with weak fairness alone it need not, as
  turn-off may win every time.  quint's step is the or of the kettle's events here."
  (:require [writ.spec :refer [spec graph ann on fair temporal]]
            [writ.spec-demo.quint-strong-fairness :as k]))

(spec writ.spec-demo.quint-strong-fairness
  "A kettle with a sensor."
  {:in {} :out {}})

(graph
  init   {:ready kettle}
  kettle {:turn-on kettle, :turn-off kettle, :sensor kettle, :stabilize kettle})

(ann kettle [{:kettle (Or :room-temperature :heating :cooling :hundred-degrees)} -> Any])

(on kettle
  {:turn-on   {:when (fn [s] (k/room? s)) :by (fn [s] (k/turn-on s))}
   :turn-off  {:when (fn [s] (k/heating? s)) :by (fn [s] (k/turn-off s))}
   :sensor    {:when (fn [s] (k/heating? s)) :by (fn [s] (k/sensor s))}
   :stabilize {:when (fn [s] (k/settling? s)) :by (fn [s] (k/stabilize s))}})

(fair :weak init)

(temporal eventually-hundred-degrees
  (eventually (fn [s] (k/hot? s)))
  :fair [[:weak (or :turn-on :turn-off :sensor :stabilize)] [:strong :sensor]])

;; the same, proved by SF1: no step lowers rank 0 but the sensor's, which reaches a hundred
;; degrees; the sensor is enabled only while heating, so a second rank, steps of step from
;; there, brings the kettle back to heating while it is short of a hundred: SF1's premise
;; that the sensor is enabled again and again.  init, a wait step, is left by its own
;; fairness first.
(temporal eventually-hundred-degrees-ranked
  (eventually (fn [s] (k/hot? s)))
  :fair [[:weak (or :turn-on :turn-off :sensor :stabilize)] [:strong :sensor]]
  :via :sensor
  :rank (fn [s] 0)
  :enable-rank (fn [s] (k/heating-distance s)))

;; with weak fairness of the sensor SF1 does not apply: no proof, and the search's lasso
(temporal eventually-hundred-degrees-weak-sensor-ranked
  (eventually (fn [s] (k/hot? s)))
  :fair [[:weak (or :turn-on :turn-off :sensor :stabilize)] [:weak :sensor]]
  :via :sensor
  :rank (fn [s] 0)
  :enable-rank (fn [s] (k/heating-distance s)))

(temporal eventually-hundred-degrees-weak-only
  (eventually (fn [s] (k/hot? s)))
  :fair [[:weak (or :turn-on :turn-off :sensor :stabilize)]])

(temporal eventually-hundred-degrees-weak-sensor
  (eventually (fn [s] (k/hot? s)))
  :fair [[:weak (or :turn-on :turn-off :sensor :stabilize)] [:weak :sensor]])
