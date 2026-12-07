(ns writ.spec-demo.termination-measure-alias)

(defn walk [n]
  (let [d (* n n)]
    (if (pos? n)
      (walk (dec n))
      0)))
