(ns writ.spec-demo.loop-count-entry)

(defn count-to [n]
  (loop [i 1 sum 0]
    (if (< i n)
      (recur (inc i) (inc sum))
      sum)))
