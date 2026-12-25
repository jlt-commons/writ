(ns writ.spec-demo.race5
  "Serve a file from whichever of five mirrors answers first: all are
  asked at once, on core.async threads, and alts!! takes the first
  answer."
  (:require [clojure.core.async :as async]))

(defn ask [{:keys [path]}]
  (if (pos? path)
    [:ok {:path path}]
    [:bad {:error :no-path}]))

(defn- mirror [path k]
  (if (zero? (mod path k))
    [:found {:body (str "from " k)}]
    [:missing {:error :not-here}]))

(defn m1 [{:keys [path]}] (mirror path 7))
(defn m2 [{:keys [path]}] (mirror path 2))
(defn m3 [{:keys [path]}] (mirror path 3))
(defn m4 [{:keys [path]}] (mirror path 4))
(defn m5 [{:keys [path]}] (mirror path 5))

(defn run [req]
  (let [[o v] (ask req)]
    (case o
      :bad [:failed v]
      :ok (let [[r] (async/alts!! [(async/thread (m1 v)) (async/thread (m2 v)) (async/thread (m3 v))
                                   (async/thread (m4 v)) (async/thread (m5 v))])
                [o2 v2] r]
            (case o2
              :found [:served v2]
              :missing [:failed v2])))))
