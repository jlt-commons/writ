(ns writ.spec-demo.loop-events
  "An event loop: a `case` on each event, with a recur in every arm.")

(defn tally [events]
  (loop [evs events n 0]
    (if (seq evs)
      (case (first evs)
        :inc (recur (rest evs) (inc n))
        :add2 (recur (rest evs) (+ n 2))
        :reset (recur (rest evs) 0)
        (recur (rest evs) n))
      n)))
