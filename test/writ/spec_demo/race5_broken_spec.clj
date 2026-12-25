(ns writ.spec-demo.race5-broken-spec
  "A pattern of the same shape as race5-spec's that the runs break: m5
  is always asked for a path above 0, and some order starts m1 before
  it."
  (:require [writ.spec :refer [spec graph never]]))

(spec writ.spec-demo.race5
  "Serve a file from the first of five mirrors to answer."
  {:in  {:path Int}
   :out {:served {:body String}
         :failed {:error Keyword}}
   :entry run})

(graph
  ask {:ok (any m1 m2 m3 m4 m5), :bad :failed}
  m1  {:found :served, :missing :failed}
  m2  {:found :served, :missing :failed}
  m3  {:found :served, :missing :failed}
  m4  {:found :served, :missing :failed}
  m5  {:found :served, :missing :failed})

;; false: once m1 has started, m5 is never asked for a path above 0
(never (m5 (fn [s] (> (:path s) 0))) (after m1))
