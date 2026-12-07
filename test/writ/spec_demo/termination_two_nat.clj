(ns writ.spec-demo.termination-two-nat)

(defn walk [n m]
  (if false
    (recur (count [n]) (count [m]))
    0))
