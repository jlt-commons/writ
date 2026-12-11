(ns writ.spec-demo.ticket-fee
  "Selling a ticket where the spec lets the driver add a booking fee to
  what reserve passes on, and pay takes it off what was paid.  `sell`
  adds the fee the spec gives, `overcharge` adds more, `plain` adds
  none, and `skip` adds it where the spec gives no fn.")

(def ^:private taken #{1 2})

(defn reserve [{:keys [seat paid]}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    [:held {:seat seat :paid paid}]))

(defn pay [{:keys [seat paid fee]}]
  (if (>= (- paid fee) 20)
    [:paid {:seat seat :receipt (- paid fee)}]
    [:short {:seat seat :owed (- 20 (- paid fee))}]))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn sell [order]
  (let [[o v] (reserve order)]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay (assoc v :fee 5))]
              (case o2
                :short [:refused p]
                :paid (let [[_ t] (issue p)] [:booked t]))))))

(defn- overcharge [order]
  (let [[o v] (reserve order)]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay (assoc v :fee 10))]
              (case o2
                :short [:refused p]
                :paid (let [[_ t] (issue p)] [:booked t]))))))

(defn- plain [order]
  (let [[o v] (reserve order)]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay v)]
              (case o2
                :short [:refused p]
                :paid (let [[_ t] (issue p)] [:booked t]))))))

(defn- skip [order]
  (let [[o v] (reserve order)]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay (assoc v :fee 5))]
              (case o2
                :short [:refused (assoc p :fee 5)]
                :paid (let [[_ t] (issue p)] [:booked t]))))))
