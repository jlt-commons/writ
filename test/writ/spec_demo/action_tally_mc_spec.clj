(ns writ.spec-demo.action-tally-mc-spec
  "action-tally-spec's properties model checked: the reachable states, the vars among
  each one's, are the certificate that total-rises holds, and a step among them breaks
  total-frozen-violated."
  (:require [writ.spec :refer [spec graph vars ann refine temporal model-check]]))

(spec writ.spec-demo.action-tally
  {:out   {:done Any, :refused Any}
   :entry count-down})

;; the inputs the search starts from, records of :n and no other key: start passes its
;; input on, so from {:n 0 :x 1} it reaches a state the search never did
(refine Start (Closed {:n (Or 0 1 2 3)}))
(ann start [Start -> Any])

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
