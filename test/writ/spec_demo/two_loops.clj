(ns writ.spec-demo.two-loops)

(defn two-loops [n]
  (loop [i 0]
    (if (< i n)
      (recur (inc i))
      (loop [j 0]
        (if (< j n)
          (recur (inc j))
          j)))))
