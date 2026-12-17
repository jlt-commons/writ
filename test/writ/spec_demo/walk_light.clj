(ns writ.spec-demo.walk-light
  "A walk light: green for a positive number, on lane 1 or 2 by its
  parity, red otherwise.")

(defn pick [{:keys [n]}]
  (if (pos? n)
    [:green {:lane (if (even? n) 2 1)}]
    [:red {:lane 0}]))

(defn signal [walker] (pick walker))
