(ns writ.spec-demo.ticket-relay
  "Selling a ticket where the routing is split: `run` calls reserve and
  routes what comes back, and reserve, once the seat is held, calls pay
  itself, so what `run` gets back from reserve may be pay's outcome.")

(def ^:private taken
  "The seats already sold."
  #{1 2})

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn reserve [{:keys [seat] :as order}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    (pay order)))

(defn run [order]
  (let [[o v] (reserve order)]
    (case o
      :paid (let [[_ t] (issue v)] [:booked t])
      (:short :taken) [:refused v])))
