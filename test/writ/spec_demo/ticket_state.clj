(ns writ.spec-demo.ticket-state
  "Selling a ticket in an event loop: the loop holds the state it is in,
  dispatches on it with case, and recurs with the next state.")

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

(defn run [order]
  (loop [state :reserve, x order]
    (case state
      :reserve (let [[o v] (reserve x)]
                 (case o :held (recur :pay v) :taken [:refused v]))
      :pay (let [[o v] (pay x)]
             (case o :paid (recur :issue v) :short [:refused v]))
      :issue (let [[_ v] (issue x)] [:booked v]))))
