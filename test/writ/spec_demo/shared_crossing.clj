(ns writ.spec-demo.shared-crossing
  "A crossing whose tally is the light's own counter: the light, a nested
  spec, updates the var this spec declares, under another name."
  (:require [writ.spec-demo.tally-light :as light]))

(def seen light/seen)

(defn arrive [{:keys [n]}] [:ok {:n n}])

(defn go [{:keys [lane]}] [:ok {:lane lane}])

(defn run [req]
  (let [[_ w] (arrive req)
        [o v] (light/signal w)]
    (case o
      :green (let [[_ c] (go v)] [:crossed c])
      :red [:waited v])))
