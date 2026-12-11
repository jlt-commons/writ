(ns writ.spec-demo.ticket-chain-slip-spec
  "ticket-chain with a guard its code breaks: pay takes 50 as paid."
  (:require [writ.spec :refer [spec graph when]]))

(spec writ.spec-demo.ticket-chain
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(when pay {:paid (fn [s] (> (:paid s) 50))})
