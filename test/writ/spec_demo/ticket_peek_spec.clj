(ns writ.spec-demo.ticket-peek-spec
  "ticket-desk's spec over a driver whose route for pay reads the order
  too, a path writ reports and does not check."
  (:require [writ.spec :refer [spec graph outcomes]]))

(spec writ.spec-demo.ticket-peek
  "Sell a seat to whoever pays for it."
  {:in    {:seat Int, :paid Int}
   :out   {:booked  {:seat Int, :receipt Int}
           :refused Any}
   :entry sell})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(outcomes pay {:paid (fn [r] (contains? r :receipt)), :short (fn [r] (contains? r :owed))})
