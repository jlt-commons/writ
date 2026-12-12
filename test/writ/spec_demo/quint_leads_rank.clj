(ns writ.spec-demo.quint-leads-rank
  "tlcLeadsTo.qnt's counter (Apache-2.0, Copyright 2022 Informal Systems), driven by
  writ.run so that the code's routing is the graph's."
  (:require [writ.run :as run]))

(defn- init [_] [:ready {:n 0}])

(defn- tick
  "quint's `step`: n' = (n + 1) % 3."
  [s]
  [:next (update s :n #(mod (inc %) 3))])

(defn count-round [x]
  (run/run 'writ.spec-demo.quint-leads-rank nil x))
