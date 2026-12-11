(ns writ.spec-demo.ticket-chain-runs-spec
  "Patterns over steps that call each other: the graph decides what it
  can, and what it cannot is not checked, since a run is not a walk of
  the graph."
  (:require [writ.spec :refer [spec graph never before]]))

(spec writ.spec-demo.ticket-chain
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(before reserve issue)
(never (pay (fn [s] (neg? (:paid s)))))
