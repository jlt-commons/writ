(ns writ.spec-demo.loop-count-equal)

(defn count-to [n]
  (loop [i 0 sum 0]
    (if (< i n)
      (recur i (inc sum))
      sum)))
