(ns writ.spec-demo.seat-chain-first-spec
  "seat-chain-first's pay-first adds to the takings in its own code before it calls
  issue: the vars a code path of it hands on are not those it was entered with, so its
  laws over them, and those of the steps after it, are noted, not claimed."
  (:require [writ.spec :refer [spec graph vars ensures at]]))

(spec writ.spec-demo.seat-chain-first
  {:in  {:seat Int, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve-first {:held pay-first, :full :refused}
  pay-first     {:paid issue, :short :refused}
  issue         {:issued :booked})

(vars {sold Nat, takings Nat})

(ensures pay-first {:paid (fn [s s' v v'] (= v v'))})

(at issue (fn [s v] (>= (:takings v) (:paid s))))
