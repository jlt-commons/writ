(ns writ.spec-demo.event-counter
  "A counter the environment drives: it starts at 0, an event counts it up to 3, another
  resets it.  `step-odd` counts up too, by a way the prover does not read; `start-bad`
  gives an outcome its graph does not have.")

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

(defn hold
  "The same count."
  [n]
  n)

(defn step-odd
  "One more, n counted as the x's of a string of n of them."
  [n]
  (inc (count (re-seq #"x" (apply str (repeat n "x"))))))

(defn- start-bad
  "The first state, under an outcome no edge has."
  [_]
  [:started 0])
