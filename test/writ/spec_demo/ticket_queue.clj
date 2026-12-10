(ns writ.spec-demo.ticket-queue
  "Selling a ticket from a queue of events: each step's outcome queues the
  event that runs the next step, and the loop takes events off the front
  until one ends the sale.")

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
  (loop [queue [[:reserve order]]]
    (let [[[event x] & later] queue]
      (case event
        :reserve (let [[o v] (reserve x)]
                   (case o
                     :held (recur (conj (vec later) [:pay v]))
                     :taken [:refused v]))
        :pay (let [[o v] (pay x)]
               (case o
                 :paid (recur (conj (vec later) [:issue v]))
                 :short [:refused v]))
        :issue (let [[_ v] (issue x)] [:booked v])))))
