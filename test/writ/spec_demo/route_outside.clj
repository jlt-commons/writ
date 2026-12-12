(ns writ.spec-demo.route-outside
  "A driver that takes its two steps in the graph's order, and a var neither step nor the
  driver touches; and `again`, a fn of its own that starts it twice, a driver the spec
  does not name.")

(def total (atom 0))

(defn start [_] [:ok {:n 1}])

(defn bump [{:keys [n]}] [:done {:n (inc n)}])

(defn go [x]
  (let [[_ v] (start x)
        [_ w] (bump v)]
    [:finished w]))

(defn again [x]
  (let [[_ v] (start x)]
    (start v)))
