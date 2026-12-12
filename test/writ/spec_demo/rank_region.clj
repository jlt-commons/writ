(ns writ.spec-demo.rank-region
  "A counter that counts from 0 up to 5 and stays there (past 5, were it ever there, it
  would count on), driven by writ.run."
  (:require [writ.run :as run]))

(defn- init [_] [:ready {:n 0}])

(defn- step [s] [:next (update s :n #(if (= % 5) 5 (inc %)))])

(defn count-to-five [x]
  (run/run 'writ.spec-demo.rank-region nil x))
