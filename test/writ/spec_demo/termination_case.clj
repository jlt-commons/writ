(ns writ.spec-demo.termination-case)

(defn walk [n]
  (case n
    0 0
    (walk 0)))
