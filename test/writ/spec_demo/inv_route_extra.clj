(ns writ.spec-demo.inv-route-extra
  "The driver of inv-route with a transition the graph lacks: bump's
  result goes round to bump again.")

(defn- start [_] [:ok {:n 1}])

(defn- bump [{:keys [n]}] [:done {:n (inc n)}])

(defn go [x]
  (let [[_ v] (start x)
        [_ w] (bump v)
        [_ u] (bump w)]
    [:finished u]))
