(ns writ.spec-demo.ticket-link
  "Selling a ticket: reserve calls pay itself, and `sell` routes the
  rest, telling pay's plain map apart by whether it has a receipt.")

(def ^:private taken #{1 2})

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    {:seat seat :receipt paid}
    {:seat seat :owed (- 50 paid)}))

(defn reserve [{:keys [seat] :as order}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    (pay order)))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn sell [order]
  (let [r (reserve order)]
    (cond
      (vector? r) [:refused (second r)]
      (contains? r :receipt) (let [[_ t] (issue r)] [:booked t])
      :else [:refused r])))
