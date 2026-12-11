(ns writ.spec-demo.mirror-first
  "A mirror server that waits for mirror-a and never looks at mirror-b's
  answer, though it asks both.")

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
      :ok (let [a (future (mirror-a v))
                _ (future (mirror-b v))
                [o2 v2] @a]
            (case o2
              :found [:served v2]
              :missing [:failed v2])))))
