(ns writ.spec-demo.measured-parity-wrong)

(defn walk [n i]
  (if (<= (* 2 (inc i)) n)
    (walk n (inc i))
    0))
