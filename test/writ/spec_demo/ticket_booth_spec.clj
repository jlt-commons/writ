(ns writ.spec-demo.ticket-booth-spec
  "ticket-desk's spec over private fns: the steps, and the driver `sell`
  that :entry names, are all defn-."
  (:require [writ.spec :refer [spec graph outcomes]]))

(spec writ.spec-demo.ticket-booth
  "Sell a seat to whoever pays for it."
  {:in    {:seat Int, :paid Int}
   :out   {:booked  {:seat Int, :receipt Int}
           :refused Any}
   :entry sell})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(outcomes pay {:paid (fn [r] (contains? r :receipt)), :short (fn [r] (contains? r :owed))})
