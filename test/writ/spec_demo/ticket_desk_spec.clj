(ns writ.spec-demo.ticket-desk-spec
  "A behaviour spec whose code routes in a driver, `sell`, named by
  :entry since it is not called run, handle or ticket-desk."
  (:require [writ.spec :refer [spec graph outcomes]]))

(spec writ.spec-demo.ticket-desk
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
