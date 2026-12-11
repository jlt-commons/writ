(ns writ.spec-demo.ticket-desk-runs-spec
  "Patterns over a graph routed by a driver, with a step read by
  `outcomes` predicates: the value an outcome passes on is the step's
  result."
  (:require [writ.spec :refer [spec graph outcomes never once after]]))

(spec writ.spec-demo.ticket-desk
  {:in    {:seat Int, :paid Int}
   :out   {:booked {:seat Int, :receipt Int} :refused Any}
   :entry sell})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(outcomes pay {:paid (fn [r] (contains? r :receipt)), :short (fn [r] (contains? r :owed))})

(after (pay (fn [s] (>= (:paid s) 50))) :booked)
(never (:pay/paid (fn [v] (< (:receipt v) 50))))
(once :pay/paid (after (reserve (fn [s] (and (= 5 (:seat s)) (>= (:paid s) 50))))))
