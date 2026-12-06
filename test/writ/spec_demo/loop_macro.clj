(ns writ.spec-demo.loop-macro)

(defn count-to [xs]
  (loop [i 0]
    (if (< i 1)
      (recur (inc i))
      (doseq [x xs] x))))
