(ns writ.spec-demo.ticket-twin-spec
  "Two chained steps that share an outcome tag, :short, sent to different
  places: the driver tells them apart by the value, and laws check it does."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-twin
  {:in    {:seat Int, :paid Int}
   :out   {:booked Any, :refused Any, :empty Any}
   :entry sell})

(graph
  reserve {:held pay, :short :empty}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
