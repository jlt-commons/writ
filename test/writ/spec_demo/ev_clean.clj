(ns writ.spec-demo.ev-clean
  "The event counter, its first step public, called only by its spec, a test and writ.")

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
