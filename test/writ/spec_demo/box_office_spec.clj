(ns writ.spec-demo.box-office-spec
  "A behaviour spec whose driver calls a nested spec, the ticket desk, by
  that spec's own driver."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.box-office
  "Let a buyer in, sell them a seat, and print the ticket."
  {:in  {:seat Int, :paid Int}
   :out {:done {:seat Int, :receipt Int}, :turned-away Any}})

(graph
  admit                     {:in writ.spec-demo.ticket-desk, :out :turned-away}
  writ.spec-demo.ticket-desk {:booked print-ticket, :refused :turned-away}
  print-ticket              {:printed :done})
