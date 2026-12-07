(ns writ.spec-demo.termination-unreachable)

(defn walk [n]
  (if false
    (walk 0)
    0))
