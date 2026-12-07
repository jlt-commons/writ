(ns writ.spec-demo.termination-false)

(defn walk [n]
  (if (pos? n)
    (walk 0)
    0))
