(ns writ.spec-demo.mirror-promise-first
  "Serve a file from a mirror: mirror-a's answer is delivered to the
  promise before mirror-b is asked, so it is always the one taken, and
  no race.")

(defn ask [{:keys [path]}]
  (if (pos? path)
    [:ok {:path path}]
    [:bad {:error :no-path}]))

(defn mirror-a [{:keys [path]}]
  (if (even? path)
    [:found {:body "from a"}]
    [:missing {:error :not-on-a}]))

(defn mirror-b [{:keys [path]}]
  (if (< path 100)
    [:found {:body "from b"}]
    [:missing {:error :not-on-b}]))

(defn run [req]
  (let [[o v] (ask req)]
    (case o
      :bad [:failed v]
      :ok (let [answer (promise)]
            (deliver answer (mirror-a v))
            (future (deliver answer (mirror-b v)))
            (let [[o2 v2] @answer]
              (case o2
                :found [:served v2]
                :missing [:failed v2]))))))
