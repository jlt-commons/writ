(ns writ.spec-demo.inv-route-vars
  "A driver that updates a var between its steps: neither step touches
  `total`, but the driver adds one to it after start.")

(def ^:private total (atom 0))

(defn- start [_] [:ok {:n 1}])

(defn- bump [{:keys [n]}] [:done {:n (inc n)}])

(defn go [x]
  (let [[_ v] (start x)
        _ (swap! total inc)
        [_ w] (bump v)]
    [:finished w]))
