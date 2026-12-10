(ns writ.spec-demo.ticket-chain
  "Selling a ticket with no driver: each step calls the next itself.")

(def ^:private taken
  "The seats already sold."
  #{1 2})

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    (issue {:seat seat :receipt paid})
    [:short {:seat seat :owed (- 50 paid)}]))

(defn reserve [{:keys [seat] :as order}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    (pay order)))
