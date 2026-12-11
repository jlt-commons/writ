(ns writ.spec-demo.ticket-twin-slip-spec
  "ticket-twin with the two :short edges swapped: `sell` sends reserve's
  :short, which holds no :owed, to :empty, and the graph says :refused."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.ticket-twin
  {:in    {:seat Int, :paid Int}
   :out   {:booked Any, :refused Any, :empty Any}
   :entry sell
   :test  false})

(graph
  reserve {:held pay, :short :refused}
  pay     {:paid issue, :short :empty}
  issue   {:issued :booked})
