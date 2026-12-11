(ns writ.spec-demo.loop-events-dec
  "An event loop whose :dec arm can take the count below zero.")

(defn tally [events]
  (loop [evs events n 0]
    (if (seq evs)
      (case (first evs)
        :inc (recur (rest evs) (inc n))
        :dec (recur (rest evs) (dec n))
        :reset (recur (rest evs) 0)
        (recur (rest evs) n))
      n)))
