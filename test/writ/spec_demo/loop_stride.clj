(ns writ.spec-demo.loop-stride)

(defn sum-evens [n]
  (loop [i 0 acc 0]
    (if (< i n)
      (recur (+ i 2) (+ acc i))
      acc)))
