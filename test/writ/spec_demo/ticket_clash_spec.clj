(ns writ.spec-demo.ticket-clash-spec
  "A behaviour spec whose driver and step disagree on an edge."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-clash
  "Sell a seat to whoever pays for it."
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
