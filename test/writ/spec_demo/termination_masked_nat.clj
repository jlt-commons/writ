(ns writ.spec-demo.termination-masked-nat)

(defn walk [n]
  (if (pos? n)
    (recur (- 0 n))
    0))
