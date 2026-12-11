(ns writ.spec-demo.loop-arms
  "A loop that branches: each arm has its own recur, and each decreases
  the measure under its own path.")

(defn pairs [n]
  (loop [i n k 0]
    (if (pos? i)
      (if (>= i 2)
        (recur (- i 2) (inc k))
        (recur (dec i) (inc k)))
      k)))
