(ns writ.spec-demo.ticket-loop
  "Selling a ticket in a loop over the steps still to run: each step's
  outcome is the event that moves the loop on to the next, or ends it.")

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
  (loop [[at & later] [:reserve :pay :issue], x order]
    (case at
      :reserve (let [[event v] (reserve x)]
                 (case event :held (recur later v) :taken [:refused v]))
      :pay (let [[event v] (pay x)]
             (case event :paid (recur later v) :short [:refused v]))
      :issue (let [[_ v] (issue x)] [:booked v]))))
