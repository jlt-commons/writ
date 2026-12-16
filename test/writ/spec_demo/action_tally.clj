(ns writ.spec-demo.action-tally
  "A countdown that adds two to a running total, a var, on every tick: the total
  never falls, which an action property over the vars says of every step."
  (:require [writ.run :as run]))

(def ^:private total (atom 0))

(defn- start [{:keys [n] :as s}]
  (if (neg? n) [:bad s] [:go s]))

(defn- tick [{:keys [n] :as s}]
  (if (pos? n)
    (do (swap! total + 2)
        [:more (update s :n dec)])
    [:stop s]))

(defn count-down [s]
  (run/run 'writ.spec-demo.action-tally nil s))
