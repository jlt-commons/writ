(ns writ.spec-demo.measured-parity-increasing)

(defn walk [n i]
  (if (pos? n)
    (walk n (inc i))
    0))
