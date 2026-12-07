(ns writ.spec-demo.termination-collection)

(defn walk [n]
  (let [z (let [termination-temp-0 n] termination-temp-0)]
    (if (pos? n)
      (walk (dec n))
      (if (neg? n)
        (walk 0)
        (recur z)))))
