(ns writ.spec-demo.walk-light-loose
  "The walk light again, under a spec that promises less of it.")

(defn pick [{:keys [n]}]
  (if (pos? n)
    [:green {:lane (if (even? n) 2 1)}]
    [:red {:lane 0}]))

(defn signal [walker] (pick walker))
