(ns writ.spec-demo.loop-stuck)

(defn spin [n]
  (loop [i 0]
    (if (< i n)
      (recur i)
      i)))
