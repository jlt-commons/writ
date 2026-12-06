(ns writ.spec-demo.loop-binding-name)

(defn count-to [loop-binding%0]
  (loop [x 0 acc 0]
    (if (< x loop-binding%0)
      (recur (inc x) (inc acc))
      acc)))
