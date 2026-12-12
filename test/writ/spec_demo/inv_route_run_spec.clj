(ns writ.spec-demo.inv-route-run-spec
  "An invariant of the vars whose driver, found by its name (`run`) as the spec names no
  :entry, updates the var between the steps: not proved of the code (writ-c7d.27)."
  (:require [writ.spec :refer [spec graph vars invariant]]))

(spec writ.spec-demo.inv-route-run
  {:in  {:x Int}
   :out {:finished {:n Int}}})

(graph
  start {:ok bump}
  bump  {:done :finished})

(vars {total Nat})

(invariant even-total (fn [s v] (even? (:total v))))
