(ns writ.spec-demo.ticket-chain-laws-spec
  "ticket-chain's steps call each other, so their step laws are read off
  the code paths that take each edge."
  (:require [writ.spec :refer [spec graph ensures when]]))

(spec writ.spec-demo.ticket-chain
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(when pay {:paid (fn [s] (>= (:paid s) 50))})
(ensures reserve {:held (fn [s s'] (= s s'))})
