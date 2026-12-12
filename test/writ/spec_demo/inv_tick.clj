(ns writ.spec-demo.inv-tick
  "A countdown that adds two to a running total on every tick: the total
  stays even, which an invariant says of every state a run reaches."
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
  (run/run 'writ.spec-demo.inv-tick nil s))
