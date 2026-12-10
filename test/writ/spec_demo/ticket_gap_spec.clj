(ns writ.spec-demo.ticket-gap-spec
  "The ticket graph over a driver, named for the graph, that misses an
  edge."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-gap
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}
   :test false})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
