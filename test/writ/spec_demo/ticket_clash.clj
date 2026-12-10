(ns writ.spec-demo.ticket-clash
  "Selling a ticket where reserve and `run` both route a held seat, and
  disagree: reserve calls pay when the order brings money, and otherwise
  returns the seat held, which `run` then issues unpaid.")

(def taken
  "The seats already sold."
  #{1 2})

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn reserve [{:keys [seat paid] :as order}]
  (cond
    (contains? taken seat) [:taken {:seat seat}]
    (pos? paid) (pay order)
    :else [:held order]))

(defn run [order]
  (let [[o v] (reserve order)]
    (case o
      :held (let [[_ t] (issue v)] [:booked t])
      :paid (let [[_ t] (issue v)] [:booked t])
      (:short :taken) [:refused v])))
