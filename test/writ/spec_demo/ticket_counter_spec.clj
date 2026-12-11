(ns writ.spec-demo.ticket-counter-spec
  "A behaviour spec whose steps the code does under other names: hold is
  `reserve`, and charge is `settle` of `price`."
  (:require [writ.spec :refer [spec graph step ensures]]))

(spec writ.spec-demo.ticket-counter
  "Sell a seat to whoever pays for it."
  {:in    {:seat Int, :paid Int}
   :out   {:booked  {:seat Int, :receipt Int}
           :refused Any}
   :entry sell})

(graph
  hold   {:held charge, :taken :refused}
  charge {:paid issue, :short :refused}
  issue  {:issued :booked})

(step hold reserve)
(step charge [price settle])

(ensures charge {:paid (fn [s s'] (= (:receipt s') (:paid s)))})
