(ns writ.spec-demo.route-outside
  "A driver that takes its two steps in the graph's order, and a var neither step nor the
  driver touches.")

(def total (atom 0))

(defn start [_] [:ok {:n 1}])

(defn bump [{:keys [n]}] [:done {:n (inc n)}])

(defn go [x]
  (let [[_ v] (start x)
        [_ w] (bump v)]
    [:finished w]))
