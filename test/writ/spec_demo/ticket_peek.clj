(ns writ.spec-demo.ticket-peek
  "Selling a ticket where `sell` routes pay's plain result by a test
  that also reads the order: whether the order's seat is a box seat.")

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

(defn sell [{:keys [seat] :as order}]
  (let [[o held] (reserve order)]
    (case o
      :held (let [p (pay held)]
              (if (or (:receipt p) (> seat 100))
                (let [[_ t] (issue p)] [:booked t])
                [:refused p]))
      :taken [:refused held])))
