(ns writ.spec-demo.ticket-graph
  "Selling a ticket with no routing of its own: `sell` hands the order to
  writ.run, which follows the spec's graph."
  (:require [writ.run :as run]))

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

(defn sell [order]
  (run/run 'writ.spec-demo.ticket-graph nil order))
