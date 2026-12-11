(ns writ.spec-demo.loop-arms-break
  "One arm of the loop counts two steps where it takes one, breaking the
  invariant.")

(defn pairs [n]
  (loop [i n k 0]
    (if (pos? i)
      (if (>= i 2)
        (recur (- i 2) (inc k))
        (recur (dec i) (+ k 2)))
      k)))
