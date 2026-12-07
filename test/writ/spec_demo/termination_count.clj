(ns writ.spec-demo.termination-count)

(defn walk-list [xs]
  (if (seq xs)
    (walk-list (rest xs))
    0))
