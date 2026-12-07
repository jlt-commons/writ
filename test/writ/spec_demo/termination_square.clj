(ns writ.spec-demo.termination-square)

(defn walk [n]
  (if (pos? n)
    (walk 0)
    0))
