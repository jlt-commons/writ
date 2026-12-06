(ns writ.spec-demo.loop-initializer-macro)

(defn count-to [xs]
  (loop [i 0
         hidden (doseq [x xs] x)]
    (if (< i 1)
      (recur (inc i) hidden)
      i)))
