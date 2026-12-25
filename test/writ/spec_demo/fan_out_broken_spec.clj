(ns writ.spec-demo.fan-out-broken-spec
  "A pattern of the same shape as fan-out-spec's that the runs break:
  c2 is always asked for a count above 0, and some order runs a1 before
  it."
  (:require [writ.spec :refer [spec graph never]]))

(spec writ.spec-demo.fan-out
  "Sum three counts worked out at once."
  {:in  {:n Int}
   :out {:done   {:sum Int}
         :failed {:error Keyword}}
   :entry run})

(graph
  start          {:ok (all a1 b1 c1), :bad :failed}
  a1             {:ok a2}
  b1             {:ok b2}
  c1             {:ok c2}
  (join a2 b2 c2) {:ok total}
  total          {:ok :done})

;; false: once a1 has run, c2 is never asked for a count above 0
(never (c2 (fn [x] (> (:n x) 0))) (after a1))
