(ns writ.spec-demo.event-counter-driven
  "The event counter with a fn of its own that calls its first step: a driver the spec
  names no :entry for.")

(defn- start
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

(defn main-loop
  "Starts the counter and counts once, by itself."
  [x]
  (let [[_ n] (start x)]
    (step n)))
