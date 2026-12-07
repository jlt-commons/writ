(ns writ.spec-demo.termination-zero)

(defn walk []
  (if false
    (recur)
    0))
