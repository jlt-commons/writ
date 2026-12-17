(ns writ.spec-demo.crossing-loose
  "The crossing, through the walk light its looser spec describes."
  (:require [writ.spec-demo.walk-light-loose :as light]))

(defn arrive [{:keys [n]}] [:ok {:n n}])

(defn go [{:keys [lane]}] [:ok {:lane lane}])

(defn run [req]
  (let [[_ w] (arrive req)
        [o v] (light/signal w)]
    (case o
      :green (let [[_ c] (go v)] [:crossed c])
      :red [:waited v])))
