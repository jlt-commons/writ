(ns writ.spec-demo.loop-lemma-shadow)

;; the loop's n shadows the parameter, and climbs for ever
(defn climb [n]
  (loop [n n]
    (if (pos? n)
      (recur (inc n))
      n)))
