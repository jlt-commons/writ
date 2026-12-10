(ns writ.spec-demo.ticket-baton
  "ticket-relay, with every fn private: run routes what reserve gives
  back, and reserve calls pay itself.")

(def ^:private taken
  "The seats already sold."
  #{1 2})

(defn- issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn- pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn- reserve [{:keys [seat] :as order}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    (pay order)))

(defn- run [order]
  (let [[o v] (reserve order)]
    (case o
      :paid (let [[_ t] (issue v)] [:booked t])
      (:short :taken) [:refused v])))
