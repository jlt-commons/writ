(ns writ.spec-demo.loop-reversed-bad)

(defn count-to [n]
  (loop [i 0 sum 0]
    (if (< i n)
      sum
      (recur (inc i) (inc sum)))))
