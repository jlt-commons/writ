(ns writ.spec-demo.ticket-hunt
  "Selling the first free seat from the one asked for: reserve hands on
  the next seat when one is taken, as often as it takes.  A caller
  routes the steps.")

(def ^:private taken #{1 2})

(defn reserve [{:keys [seat paid]}]
  (if (contains? taken seat)
    [:taken {:seat (inc seat) :paid paid}]
    [:held {:seat seat :paid paid}]))

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])
