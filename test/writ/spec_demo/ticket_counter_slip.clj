(ns writ.spec-demo.ticket-counter-slip
  "ticket-counter with a settle that keeps no receipt.")

(def ^:private taken #{1 2})

(defn reserve [{:keys [seat paid]}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    [:held {:seat seat :paid paid}]))

(defn price [o] (assoc o :owed (max 0 (- 50 (:paid o)))))

(defn settle [o]
  (if (zero? (:owed o))
    [:paid {:seat (:seat o) :receipt 0}]
    [:short {:seat (:seat o) :owed (:owed o)}]))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn sell [order]
  (let [[o held] (reserve order)]
    (case o
      :held (let [[p v] (settle (price held))]
              (case p
                :paid (let [[_ t] (issue v)] [:booked t])
                :short [:refused v]))
      :taken [:refused held])))
