(ns writ.spec-demo.invoice
  "Settling an invoice.  The settled invoice's state says what happens
  next.")

(defn settle [{:keys [amount paid]}]
  (if (>= paid amount)
    {:status :paid :amount amount}
    {:status :due :amount amount :owed (- amount paid)}))

(defn receipt [inv]
  [:sent {:receipt (:amount inv)}])

(defn remind [inv]
  [:sent {:reminder (:owed inv)}])
