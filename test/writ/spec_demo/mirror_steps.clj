(ns writ.spec-demo.mirror-steps
  "Serve a file from whichever of two mirrors answers first, with no
  driver: ask races them itself, each in a future delivering to one
  promise, and gives back the first answer.")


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
    (let [v {:path path}
          answer (promise)]
      (future (deliver answer (mirror-a v)))
      (future (deliver answer (mirror-b v)))
      @answer)
    [:bad {:error :no-path}]))
