(ns writ.spec-demo.ticket-spin-spec
  "A behaviour spec whose driver loops back to a step it was in before."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-spin
  "Sell the first free seat from the one asked for."
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken reserve}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
