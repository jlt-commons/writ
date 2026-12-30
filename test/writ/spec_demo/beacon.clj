(ns writ.spec-demo.beacon
  "A light the environment turns through three positions, for ever.")

(defn turn
  "The position after s."
  [s]
  (update s :n (fn [n] (mod (inc n) 3))))
