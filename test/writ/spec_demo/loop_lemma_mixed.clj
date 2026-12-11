(ns writ.spec-demo.loop-lemma-mixed)

;; a loop, then a self-call on half of n
(defn rounds [n]
  (loop [i 0]
    (if (< i n)
      (recur (inc i))
      (if (pos? n) (rounds (quot n 2)) 0))))
