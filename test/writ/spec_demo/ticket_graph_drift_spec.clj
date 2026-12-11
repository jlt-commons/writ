(ns writ.spec-demo.ticket-graph-drift-spec
  "ticket-graph's spec held to runs that do not fit it: one takes a
  move the graph does not have, one breaks a pattern, and one is cut
  short before the pattern is decided."
  (:require [writ.spec :refer [spec graph never recorded]]))

(spec writ.spec-demo.ticket-graph
  {:in    {:seat Int, :paid Int}
   :out   {:booked {:seat Int, :receipt Int}, :refused Any}
   :entry sell})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(never (issue (fn [v] (< (:receipt v) 50))))

(recorded "test/writ/spec_demo/ticket_graph_drift_runs.edn")
