(ns writ.spec-demo.mirror
  "Serve a file from whichever of two mirrors answers first: both are
  asked at once, on core.async threads, and alts!! takes the first
  answer."
  (:require [clojure.core.async :as async]))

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
      :ok (let [[r] (async/alts!! [(async/thread (mirror-a v)) (async/thread (mirror-b v))])
                [o2 v2] r]
            (case o2
              :found [:served v2]
              :missing [:failed v2])))))
