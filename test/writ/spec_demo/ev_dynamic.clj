(ns writ.spec-demo.ev-dynamic
  "The event counter, its first step public, for a driver in another namespace to call.")

(defn start
  "The first state: 0."
  [_]
  [:ready 0])

(defn step
  "One more."
  [n]
  (inc n))

(defn reset
  "Back to 0."
  [_]
  0)
