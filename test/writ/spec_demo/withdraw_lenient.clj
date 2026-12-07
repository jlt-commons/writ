(ns writ.spec-demo.withdraw-lenient
  "An overdraft check one off: withdrawing the whole balance is refused.")

(defn withdraw [bal amt]
  (cond (zero? amt) [:Zero]
        (zero? bal) [:Empty]
        (<= bal amt) [:Insufficient]
        :else [:Ok (- bal amt)]))
