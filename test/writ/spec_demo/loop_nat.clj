(ns writ.spec-demo.loop-nat)

(defn count-to [n]
  (loop [i 0 sum 0]
    (if (< i n)
      (recur (inc i) (dec sum))
      sum)))
