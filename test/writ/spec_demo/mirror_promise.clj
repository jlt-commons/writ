(ns writ.spec-demo.mirror-promise
  "Serve a file from whichever of two mirrors answers first: each is
  asked in a future that delivers its answer to one promise, and the
  first delivered is the one taken.")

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
            (future (deliver answer (mirror-a v)))
            (future (deliver answer (mirror-b v)))
            (let [[o2 v2] @answer]
              (case o2
                :found [:served v2]
                :missing [:failed v2]))))))
