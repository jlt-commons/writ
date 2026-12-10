(ns writ.spec-demo.ticket-baton-spec
  "ticket-relay's spec over private fns: a private driver and a private
  step route the graph together."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-baton
  "Sell a seat to whoever pays for it."
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
