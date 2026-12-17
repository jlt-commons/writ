(ns writ.spec-demo.inv-sink
  "A countdown with a step it takes only from a negative count, which a run
  never has at tick: fix is never reached."
  (:require [writ.run :as run]))

(defn- start [{:keys [n]}]
  (if (neg? n) [:bad {:n n}] [:go {:n n}]))

(defn- tick [{:keys [n]}]
  (cond (neg? n) [:fix {:n n}]
        (pos? n) [:more {:n (dec n)}]
        :else [:stop {:n n}]))

(defn- fix [_] [:back {:n 0}])

(defn count-down [s]
  (run/run 'writ.spec-demo.inv-sink nil s))
