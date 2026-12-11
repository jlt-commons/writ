(ns writ.spec-demo.ticket-dropped
  "Selling a ticket where reserve forgets what was paid: it passes on the
  seat alone, and pay reads :paid, which nothing before it brings.")

(def ^:private taken #{1 2})

(defn reserve [{:keys [seat]}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    [:held {:seat seat}]))

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])
