(ns writ.spec-demo.inv-route-vars-spec
  "An invariant of the vars whose graph obligations all prove, though the
  driver updates the var between the steps: not proved of the code."
  (:require [writ.spec :refer [spec graph vars invariant]]))

(spec writ.spec-demo.inv-route-vars
  {:in    {:x Int}
   :out   {:finished {:n Int}}
   :entry go})

(graph
  start {:ok bump}
  bump  {:done :finished})

(vars {total Nat})

(invariant even-total (fn [s v] (even? (:total v))))
