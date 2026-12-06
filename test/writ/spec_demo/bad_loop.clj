(ns writ.spec-demo.bad-loop)

(defn bad-loop [n]
  (loop [i 0]
    (recur (inc i))))
