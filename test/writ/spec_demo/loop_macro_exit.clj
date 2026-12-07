(ns writ.spec-demo.loop-macro-exit)

(defn spin [n xs]
  (loop [i n]
    (if (neg? i)
      (do (doseq [x xs] x) 0)
      (recur (inc i)))))
