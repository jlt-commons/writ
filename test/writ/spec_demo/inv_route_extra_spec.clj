(ns writ.spec-demo.inv-route-extra-spec
  "An invariant whose graph obligations all prove; it holds of the code
  only as far as the code takes the graph's transitions and no other."
  (:require [writ.spec :refer [spec graph invariant]]))

(spec writ.spec-demo.inv-route-extra
  {:in    {:x Int}
   :out   {:finished {:n Int}}
   :entry go})

(graph
  start {:ok bump}
  bump  {:done :finished})

(invariant positive {bump (fn [s] (pos? (:n s)))
                     :finished (fn [s] (pos? (:n s)))})
