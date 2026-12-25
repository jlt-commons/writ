(ns writ.spec-demo.race5-spec
  "`any` races five steps: a pattern over every order of every set of
  them that may have started when one finishes, composed at once, so it
  may be proved."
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

;; once m1 has started, m5 is never asked for a path below 1
(never (m5 (fn [s] (< (:path s) 1))) (after m1))
