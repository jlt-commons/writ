(ns writ.spec-demo.tollgate
  "A toll gate the environment drives: a coin from outside opens it, and `admit` lets one
  car through.  The coins taken and the cars let through are atoms the steps share.")

(def coins (atom 0))
(def cars (atom 0))

(defn start [_] [:ready {}])

(defn pay
  "A coin, from outside: counted, the gate's value passed on."
  [v]
  (swap! coins inc)
  v)

(defn admit
  "Let one car through."
  [v]
  (swap! cars inc)
  [:through v])
