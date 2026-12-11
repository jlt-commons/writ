(ns writ.spec-demo.loop-lemma-count)

(defn tally [xs]
  (loop [ys xs k 0]
    (if (seq ys)
      (recur (rest ys) (inc k))
      k)))
