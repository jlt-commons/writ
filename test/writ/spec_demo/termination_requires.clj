(ns writ.spec-demo.termination-requires)

(defn walk [n]
  (if (pos? n)
    (walk (dec n))
    0))
