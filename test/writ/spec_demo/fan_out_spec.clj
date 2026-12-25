(ns writ.spec-demo.fan-out-spec
  "A pattern over three branches of two steps each, whose positions may
  run in 34650 orders: composed over all of them at once, so it may be
  proved."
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

;; once a1 has run, c2 is never asked for a count below 1, whatever order the branches run in
(never (c2 (fn [x] (< (:n x) 1))) (after a1))
