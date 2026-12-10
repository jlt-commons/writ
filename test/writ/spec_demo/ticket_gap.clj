(ns writ.spec-demo.ticket-gap
  "Selling a ticket whose driver never turns away a taken seat: it has
  no arm for :taken.")

(def ^:private taken #{1 2})

(defn reserve [{:keys [seat paid]}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    [:held {:seat seat :paid paid}]))

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn ticket-gap [order]
  (let [[o v] (reserve order)]
    (case o
      :held (let [[o2 p] (pay v)]
              (case o2
                :paid (let [[_ t] (issue p)] [:booked t])
                :short [:refused p])))))
