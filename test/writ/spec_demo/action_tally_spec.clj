(ns writ.spec-demo.action-tally-spec
  "Action properties over a spec's vars: A reads the vars before and after a step,
  (fn [s t v w] ..), and the view may too, (fn [s v] ..).  total-rises, [][total' >=
  total]_total, holds, proved by induction with the vars in the state;
  total-frozen-violated, [][total' = total]_total, is broken by the first tick that
  counts."
  (:require [writ.spec :refer [spec graph vars ann temporal]]))

(spec writ.spec-demo.action-tally
  {:in    {:n Int}
   :out   {:done Any, :refused Any}
   :entry count-down})

(graph
  start {:go tick, :bad :refused}
  tick  {:more tick, :stop :done})

(vars {total Nat})

(ann tick [{:n Int} -> Any])

;; [][total' >= total]_total
(temporal total-rises
  (always-action (fn [s t v w] (<= (:total v) (:total w))) :keep (fn [s v] (:total v))))

;; [][total' = total]_total
(temporal total-frozen-violated
  (always-action (fn [s t v w] (= (:total v) (:total w))) :keep (fn [s v] (:total v))))
