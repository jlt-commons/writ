(ns writ.spec-demo.loop-add)

(defn add-to [n m]
  (loop [i 0 sum m]
    (if (< i n)
      (recur (inc i) (inc sum))
      sum)))
