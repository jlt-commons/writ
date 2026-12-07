(ns writ.spec-demo.loop-nested-recur)

(defn count-to [n]
  (loop [i 0 sum 0]
    (if (< i n)
      (if (= sum i)
        (recur (inc i) (inc sum))
        (recur (inc i) sum))
      sum)))
