(ns writ.spec-demo.ticket-hunt-slip-spec
  "ticket-hunt with an invariant on the loop's root that the loop does
  not keep: from seat 2, which is taken, reserve hands on seat 3."
  (:require [writ.spec :refer [spec graph at]]))

(spec writ.spec-demo.ticket-hunt
  {:in  {:seat Nat, :paid Int}
   :out {:booked Any, :refused Any}
   :test false})

(graph
  reserve {:held pay, :taken reserve}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(at reserve (fn [s] (not= 3 (:seat s))))
