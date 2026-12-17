(ns writ.spec-demo.crossing
  "A crossing: a walker arrives, the light (a nested spec) says whether
  they cross, and on green they go in the lane it gives."
  (:require [writ.spec-demo.walk-light :as light]))

(defn arrive [{:keys [n]}] [:ok {:n n}])

(defn go [{:keys [lane]}] [:ok {:lane lane}])

(defn run [req]
  (let [[_ w] (arrive req)
        [o v] (light/signal w)]
    (case o
      :green (let [[_ c] (go v)] [:crossed c])
      :red [:waited v])))
