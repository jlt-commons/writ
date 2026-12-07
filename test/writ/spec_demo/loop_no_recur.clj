(ns writ.spec-demo.loop-no-recur)

(defn count-to [n]
  (loop [i 0 sum 0]
    (if (< i n)
      sum
      sum)))
