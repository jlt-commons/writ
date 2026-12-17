(ns writ.spec-demo.seat-chain-spec
  "seat-chain's steps call each other, and their laws over the vars are read off the code
  paths: `pay` updates no var in its own code, so the vars it hands `issue` are those it
  was entered with, and `issue`'s laws over them compose."
  (:require [writ.spec :refer [spec graph vars ensures when]]))

(spec writ.spec-demo.seat-chain
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :full :refused}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(vars {sold Nat, takings Nat})

;; reserve hands pay a seat only while some are left
(when reserve {:held (fn [s s' v] (< (:sold v) 100))})

;; pay hands issue the vars it was given
(ensures pay {:paid (fn [s s' v v'] (= v v'))})

;; issue counts the seat it sells, and leaves the takings
(ensures issue (fn [s s' v v'] (and (= (:sold v') (inc (:sold v))) (= (:takings v') (:takings v)))))
