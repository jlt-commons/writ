(ns writ.spec-demo.loop-lex)

(defn count-to [n]
  (loop [i 0 j 0]
    (if (< j n)
      (recur i (inc j))
      i)))
