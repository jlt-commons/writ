(ns writ.spec-demo.box-office-inv-spec
  "The box office's invariant, through a nested spec: whatever the ticket
  desk books, as its interface promises, the ticket printed has a seat."
  (:require [writ.spec :refer [spec graph invariant]]))

(spec writ.spec-demo.box-office
  {:in  {:seat Int, :paid Int}
   :out {:done {:seat Int, :receipt Int}, :turned-away Any}})

(graph
  admit                     {:in writ.spec-demo.ticket-desk, :out :turned-away}
  writ.spec-demo.ticket-desk {:booked print-ticket, :refused :turned-away}
  print-ticket              {:printed :done})

(invariant seated {print-ticket (fn [s] (int? (:seat s)))
                   :done (fn [t] (int? (:seat t)))})
