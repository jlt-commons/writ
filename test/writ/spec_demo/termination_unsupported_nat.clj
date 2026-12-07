(ns writ.spec-demo.termination-unsupported-nat)

(defn walk [n]
  (if (pos? n)
    (recur (count [n]))
    0))
