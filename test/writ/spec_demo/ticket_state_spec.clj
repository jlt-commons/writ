(ns writ.spec-demo.ticket-state-spec
  "A behaviour spec whose code routes in a loop over its state, its driver `run`."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-state
  "Sell a seat to whoever pays for it."
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

