(ns writ.spec-demo.ticket-fee-over-spec
  "A ticket sale whose spec lets the driver, `overcharge`, add a booking fee
  to what reserve passes on."
  (:require [writ.spec :refer [spec graph passes]]))

(spec writ.spec-demo.ticket-fee
  "Sell a seat, charging a booking fee."
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}
   :entry overcharge})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

;; reserve's hold is handed on with the fee added
(passes reserve {:held (fn [v] (assoc v :fee 5))})
