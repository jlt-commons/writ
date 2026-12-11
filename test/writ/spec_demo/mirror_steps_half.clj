(ns writ.spec-demo.mirror-steps-half
  "As mirror-steps, but ask only ever asks mirror-a, where the graph
  races both.")


(defn mirror-a [{:keys [path]}]
  (if (even? path)
    [:found {:body "from a"}]
    [:missing {:error :not-on-a}]))

(defn mirror-b [{:keys [path]}]
  (if (< path 100)
    [:found {:body "from b"}]
    [:missing {:error :not-on-b}]))

(defn ask [{:keys [path]}]
  (if (pos? path)
    (mirror-a {:path path})
    [:bad {:error :no-path}]))
