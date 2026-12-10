(ns writ.spec-demo.ticket-detour-spec
  "The ticket graph over a driver that pays for a taken seat."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-detour
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}
   :test false})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
