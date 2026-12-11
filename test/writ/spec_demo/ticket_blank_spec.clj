(ns writ.spec-demo.ticket-blank-spec
  "A behaviour spec whose target is not written yet: its plan reads the
  spec alone."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-blank
  "Sell a seat to whoever pays for it."
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid :booked, :short :refused})
