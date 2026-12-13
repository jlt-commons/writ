(ns writ.spec-demo.route-outside-spec
  "An invariant of the vars whose :entry takes the graph's transitions and changes no var,
  while code in another namespace drives the steps and updates the var: not proved of the
  code (writ-c7d.42)."
  (:require [writ.spec :refer [spec graph vars invariant]]))

(spec writ.spec-demo.route-outside
  {:in    {:x Int}
   :out   {:finished {:n Int}}
   :entry go})

(graph
  start {:ok bump}
  bump  {:done :finished})

(vars {total Nat})

(invariant even-total (fn [s v] (even? (:total v))))
