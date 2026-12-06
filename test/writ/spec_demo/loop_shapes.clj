(ns writ.spec-demo.loop-shapes)

(defn count-to [n]
  (loop [i 0 sum 0]
    (if (< i n)
      (recur (inc i) (inc sum))
      sum)))
