(ns writ.spec-demo.ticket-twin
  "Selling a ticket: reserve calls pay itself, and both can say :short,
  reserve when the order offers nothing, pay when it offers too little.
  `sell` tells them apart by what the value holds.")

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn reserve [{:keys [seat paid] :as order}]
  (if (<= paid 0)
    [:short {:seat seat}]
    (pay order)))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn sell [order]
  (let [[o v] (reserve order)]
    (case o
      :paid (let [[_ t] (issue v)] [:booked t])
      :short (if (contains? v :owed) [:refused v] [:empty v]))))
