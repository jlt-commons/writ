(ns writ.spec-demo.loop-ratio)

(defn spin [n]
  (loop [x (/ n 2)]
    (if (pos? x)
      (recur (mod x 1))
      x)))
