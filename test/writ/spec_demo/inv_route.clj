(ns writ.spec-demo.inv-route
  "A driver that calls its two steps in the order the graph gives.")

(defn- start [_] [:ok {:n 1}])

(defn- bump [{:keys [n]}] [:done {:n (inc n)}])

(defn go [x]
  (let [[_ v] (start x)
        [_ w] (bump v)]
    [:finished w]))
