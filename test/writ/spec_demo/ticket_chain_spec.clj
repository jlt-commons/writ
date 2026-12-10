(ns writ.spec-demo.ticket-chain-spec
  "A behaviour spec whose steps call each other: the routing is in the
  steps."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-chain
  "Sell a seat to whoever pays for it."
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
