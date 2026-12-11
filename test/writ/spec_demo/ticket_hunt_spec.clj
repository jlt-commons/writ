(ns writ.spec-demo.ticket-hunt-spec
  "A loop that changes what it passes round, whose root is the first
  step: the steps after it range over any value of :in's type, and a law
  shows the loop keeps that type."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-hunt
  "Sell the first free seat from the one asked for."
  {:in  {:seat Int, :paid Int}
   :out {:booked {:seat Int, :receipt Int}, :refused {:seat Int, :owed Int}}})

(graph
  reserve {:held pay, :taken reserve}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})
