(ns writ.spec-demo.loop-capture)

(defn count-to [loop-param%0]
  (loop [i 0 sum 0]
    (if (< i 10)
      (recur (inc i) (inc sum))
      sum)))
