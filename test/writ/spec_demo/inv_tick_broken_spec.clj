(ns writ.spec-demo.inv-tick-broken-spec
  "An invariant a run breaks: the total stays below 4.  Its check fails
  with the run from :in that reaches a state breaking it."
  (:require [writ.spec :refer [spec graph vars invariant ann]]))

(spec writ.spec-demo.inv-tick
  {:in    {:n Int}
   :out   {:done Any, :refused Any}
   :entry count-down})

(graph
  start {:go tick, :bad :refused}
  tick  {:more tick, :stop :done})

(vars {total Nat})

(ann tick [{:n Int} -> Any])

(invariant small (fn [s v] (< (:total v) 4)))
