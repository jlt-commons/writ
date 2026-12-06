(ns writ.spec-demo.loop-count-return)

(defn count-to [n]
  (loop [i 0 sum 0]
    (if (< i n)
      (recur (inc i) (inc sum))
      (inc sum))))
