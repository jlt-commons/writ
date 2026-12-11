(ns writ.spec-demo.ticket-counter
  "Selling a ticket, as ticket-desk does, with steps its spec names
  otherwise: the graph's hold is `reserve`, and its charge is `price`
  then `settle`.")

(def ^:private taken #{1 2})

(defn reserve [{:keys [seat paid]}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    [:held {:seat seat :paid paid}]))

(defn price [o] (assoc o :owed (max 0 (- 50 (:paid o)))))

(defn settle [o]
  (if (zero? (:owed o))
    [:paid {:seat (:seat o) :receipt (:paid o)}]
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
