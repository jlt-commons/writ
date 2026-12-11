(ns writ.spec-demo.loop-lemma)

(defn steps [n]
  (loop [i n k 0]
    (if (pos? i)
      (recur (dec i) (inc k))
      k)))
