(ns writ.spec-demo.loop-lemma-spin)

;; never stops for a positive n: the recur leaves i as it was
(defn steps [n]
  (loop [i n k 0]
    (if (pos? i)
      (recur i (inc k))
      k)))
