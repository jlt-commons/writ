(ns writ.spec-demo.ticket-relay-spec
  "A behaviour spec routed partly by a driver and partly by a step."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-relay
  "Sell a seat to whoever pays for it."
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
