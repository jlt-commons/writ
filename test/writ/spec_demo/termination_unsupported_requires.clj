(ns writ.spec-demo.termination-unsupported-requires)

(defn walk [n]
  (if (pos? n)
    (walk (dec n))
    0))
