(ns writ.spec-demo.ticket-desk-laws-spec
  "ticket-desk's pay returns plain maps, read by predicates, and a driver
  routes the graph; its step laws hold on what it passes on."
  (:require [writ.spec :refer [spec graph outcomes ensures when]]))

(spec writ.spec-demo.ticket-desk
  {:in    {:seat Int, :paid Int}
   :out   {:booked Any, :refused Any}
   :entry sell})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(outcomes pay {:paid (fn [r] (contains? r :receipt)), :short (fn [r] (contains? r :owed))})
(ensures pay {:paid (fn [s s'] (= (:receipt s') (:paid s)))})
(when pay {:short (fn [s s'] (< (:paid s) 50))})
