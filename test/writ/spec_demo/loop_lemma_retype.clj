(ns writ.spec-demo.loop-lemma-retype)

;; ys starts a list but is rebound to a string
(defn chars-left [xs]
  (loop [ys xs k 0]
    (if (seq ys)
      (recur (str (rest ys)) (inc k))
      k)))
