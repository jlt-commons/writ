(ns writ.spec-demo.inv-tick-spec
  "The countdown's invariants: what holds in every state a run reaches,
  proved by induction over the graph's transitions."
  (:require [writ.spec :refer [spec graph vars invariant ann]]))

(spec writ.spec-demo.inv-tick
  {:in    {:n Int}
   :out   {:done Any, :refused Any}
   :entry count-down})

(graph
  start {:go tick, :bad :refused}
  tick  {:more tick, :stop :done})

(vars {total Nat})

;; what tick's values range over, which the induction quantifies over there
(ann tick [{:n Int} -> Any])

;; the total is even in every state: inductive on its own
(invariant even-total (fn [s v] (even? (:total v))))

;; no state at tick has a negative count
(invariant counting {tick (fn [s] (<= 0 (:n s)))})

;; the total is never 3 more than a multiple of 4: true of every run, but
;; not inductive on its own; with even-total it is
(invariant never-three (fn [s v] (not= 3 (mod (:total v) 4))) :by [even-total])
