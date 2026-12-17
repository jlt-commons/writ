(ns writ.spec-demo.event-tally
  "A tally the environment drives, kept in an atom: an event counts it up to 3, another
  resets it, and the value passed along is :on throughout.  The event counter
  (writ.spec-demo.event-counter) with its count in a var.")

(def tally (atom 0))

(defn- start
  "The first state: the tally as its def gives it."
  [_]
  [:ready :on])

(defn below-three? [] (< @tally 3))

(defn at-three? [] (= 3 @tally))

(defn step
  "One more."
  [v]
  (swap! tally inc)
  v)

(defn reset
  "Back to 0."
  [v]
  (reset! tally 0)
  v)
