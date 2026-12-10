(ns writ.spec-demo.ticket-desk
  "Selling a ticket.  `sell` routes: it calls each step and picks the
  next by the outcome its result is tagged with, or, for `pay`, which
  returns a plain map, by whether the map has a receipt.")

(def ^:private taken #{1 2})

(defn reserve [{:keys [seat paid]}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    [:held {:seat seat :paid paid}]))

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    {:seat seat :receipt paid}
    {:seat seat :owed (- 50 paid)}))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn sell [order]
  (let [[o held] (reserve order)]
    (case o
      :held (let [p (pay held)]
              (if (:receipt p)
                (let [[_ t] (issue p)] [:booked t])
                [:refused p]))
      :taken [:refused held])))
