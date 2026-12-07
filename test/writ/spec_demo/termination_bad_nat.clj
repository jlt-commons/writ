(ns writ.spec-demo.termination-bad-nat)

(defn walk [n]
  (if (pos? n)
    (walk (- 0 n))
    0))
