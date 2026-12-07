(ns writ.spec-demo.wallet
  "Withdrawing from a wallet that may be frozen.")

(defn withdraw [bal amt frozen?]
  (cond frozen? [:Frozen]
        (< bal amt) [:Insufficient]
        :else [:Ok (- bal amt)]))
