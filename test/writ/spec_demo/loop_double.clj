(ns writ.spec-demo.loop-double)

(defn spin [n]
  (loop [x (/ (double n) 2)]
    (if (pos? x)
      (recur (mod x 1))
      0)))
