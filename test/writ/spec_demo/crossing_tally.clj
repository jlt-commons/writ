(ns writ.spec-demo.crossing-tally
  "The crossing with a tally of the walkers who crossed, a var: the walk
  light, a nested spec, touches no state of the crossing's."
  (:require [writ.spec-demo.walk-light :as light]))

(def crossed (atom 0))

(defn arrive [{:keys [n]}] [:ok {:n n}])

(defn go [{:keys [lane]}] (swap! crossed inc) [:ok {:lane lane}])

(defn run [req]
  (let [[_ w] (arrive req)
        [o v] (light/signal w)]
    (case o
      :green (let [[_ c] (go v)] [:crossed c])
      :red [:waited v])))
