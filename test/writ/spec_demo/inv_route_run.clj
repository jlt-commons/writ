(ns writ.spec-demo.inv-route-run
  "inv-route-vars with its driver named `run` and no :entry: writ finds the
  driver by its name, and it updates `total` between the steps.")

(def ^:private total (atom 0))

(defn- start [_] [:ok {:n 1}])

(defn- bump [{:keys [n]}] [:done {:n (inc n)}])

(defn run [x]
  (let [[_ v] (start x)
        _ (swap! total inc)
        [_ w] (bump v)]
    [:finished w]))
