(ns writ.spec-demo.ticket-bulk-spec
  "ticket-chain-spec over code with calls the graph has no edge for, on
  paths writ does not read to their end."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-bulk
  "Sell a seat to whoever pays for it."
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
