(ns writ.spec-demo.ticket-turn
  "Selling a ticket in a loop that holds its state in a map, tests it
  with cond, and recurs with the next state.")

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
  (loop [{:keys [at x]} {:at :reserve, :x order}]
    (cond
      (= at :reserve) (let [[o v] (reserve x)]
                        (if (= o :held) (recur {:at :pay, :x v}) [:refused v]))
      (= at :pay) (let [[o v] (pay x)]
                    (cond (= o :paid) (recur {:at :issue, :x v})
                          :else [:refused v]))
      :else (let [[_ v] (issue x)] [:booked v]))))
