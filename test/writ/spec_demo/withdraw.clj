(ns writ.spec-demo.withdraw
  "Taking money out of a balance, refusing a zero amount, an empty account
  and an overdraft, in that order.")

(defn withdraw [bal amt]
  (cond (zero? amt) [:Zero]
        (zero? bal) [:Empty]
        (< bal amt) [:Insufficient]
        :else [:Ok (- bal amt)]))
