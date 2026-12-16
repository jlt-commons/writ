(ns writ.spec-demo.action-tally-mc-spec
  "action-tally-spec's properties model checked: the reachable states, the vars among
  each one's, are the certificate that total-rises holds, and a step among them breaks
  total-frozen-violated."
  (:require [writ.spec :refer [spec graph vars ann temporal model-check]]))

(spec writ.spec-demo.action-tally
  {:in    {:n (Or 0 1 2 3)}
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

(model-check {})
