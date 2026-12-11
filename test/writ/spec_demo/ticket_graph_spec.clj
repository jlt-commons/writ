(ns writ.spec-demo.ticket-graph-spec
  "A behaviour spec whose code routes through writ.run: the routing is
  the graph, and the runs recorded from real use are held to it."
  (:require [writ.spec :refer [spec graph before never recorded]]))

(spec writ.spec-demo.ticket-graph
  "Sell a seat to whoever pays for it."
  {:in    {:seat Int, :paid Int}
   :out   {:booked  {:seat Int, :receipt Int}
           :refused Any}
   :entry sell})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(before reserve pay)
(never (issue (fn [v] (< (:receipt v) 50))))

(recorded "test/writ/spec_demo/ticket_graph_runs.edn")
