(ns writ.spec-demo.ticket-link-spec
  "A driver that tests, by pay's predicates, what a call of reserve
  gives back, where reserve calls pay."
  (:require [writ.spec :refer [spec graph outcomes]]))

(spec writ.spec-demo.ticket-link
  {:in    {:seat Int, :paid Int}
   :out   {:booked Any, :refused Any}
   :entry sell})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(outcomes pay {:paid (fn [r] (contains? r :receipt)), :short (fn [r] (contains? r :owed))})
