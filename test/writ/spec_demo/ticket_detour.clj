(ns writ.spec-demo.ticket-detour
  "Selling a ticket whose driver takes a seat that is taken to payment
  anyway: an edge the graph does not have.")

(def ^:private taken #{1 2})

(defn reserve [{:keys [seat paid]}]
  (if (contains? taken seat)
    [:taken {:seat seat :paid paid}]
    [:held {:seat seat :paid paid}]))

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn handle [order]
  (let [[o v] (reserve order)
        [o2 p] (pay v)]
    (if (= o2 :paid)
      (let [[_ t] (issue p)] [:booked t])
      [:refused p])))
