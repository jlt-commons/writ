(ns writ.spec-demo.ticket-hunt-laws-spec
  "ticket-hunt with an invariant stated on the loop's root: what reaches
  reserve, from :in or round the loop, has a seat that is not negative.
  The steps after the loop compose over it."
  (:require [writ.spec :refer [spec graph ensures at]]))

(spec writ.spec-demo.ticket-hunt
  {:in  {:seat Nat, :paid Int}
   :out {:booked Any, :refused Any}})

(graph
  reserve {:held pay, :taken reserve}
  pay     {:paid issue, :short :refused}
  issue   {:issued :booked})

(at reserve (fn [s] (<= 0 (:seat s))))
(at pay (fn [s] (not (contains? #{1 2} (:seat s)))))
(ensures issue {:issued (fn [s s'] (<= 0 (:seat s')))})
