(ns writ.spec-demo.loop-count-positional)

(defn count-to [n]
  (loop [x 0 acc 0]
    (if (< x n)
      (recur (inc x) (inc acc))
      acc)))
