(ns writ.spec-demo.withdraw-reordered
  "The overdraft check made before the empty-account check.")

(defn withdraw [bal amt]
  (cond (zero? amt) [:Zero]
        (< bal amt) [:Insufficient]
        (zero? bal) [:Empty]
        :else [:Ok (- bal amt)]))
