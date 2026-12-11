(ns writ.spec-demo.loop-arms-stall
  "One arm of the loop does not move i, so the loop may never stop.")

(defn pairs [n]
  (loop [i n k 0]
    (if (pos? i)
      (if (>= i 2)
        (recur i (inc k))
        (recur (dec i) (inc k)))
      k)))
