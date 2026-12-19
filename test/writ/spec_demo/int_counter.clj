(ns writ.spec-demo.int-counter
  "A count that events from outside add any integer to.")

(defn- start [x] [:ok (assoc x :n 0)])

(defn can-add? [s k] (<= 0 (+ (:n s) k)))

(defn add [s k] (update s :n + k))
