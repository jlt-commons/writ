(ns writ.spec-demo.measured-parity)

(defn walk [n i]
  (if (<= (* 2 (inc i)) n)
    (walk n (inc i))
    (- n (* 2 i))))
