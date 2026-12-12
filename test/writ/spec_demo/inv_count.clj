(ns writ.spec-demo.inv-count
  "A countdown with no state beyond the value it passes round: each tick
  hands on a count one lower, while it is above zero."
  (:require [writ.run :as run]))

(defn- start [{:keys [n]}]
  (if (neg? n) [:bad {:n n}] [:go {:n n}]))

(defn- tick [{:keys [n]}]
  (if (pos? n) [:more {:n (dec n)}] [:stop {:n n}]))

(defn count-down [s]
  (run/run 'writ.spec-demo.inv-count nil s))
