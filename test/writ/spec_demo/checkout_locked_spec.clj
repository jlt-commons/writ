(ns writ.spec-demo.checkout-locked-spec
  "A guard no amount meets from the start: an odd amount equal to an even
  total. No run gets past :placed, and the report says which guard kept
  refusing."
  (:require [writ.spec :refer [spec ann refine graph]]))

(spec writ.spec-demo.checkout {:test false})

(ann pay [Placed Nat -> Paid]
  {:when (fn [o amt] (and (= amt (second o)) (odd? amt)))})
(ann ship [Paid -> Shipped])

(refine Placed  [o (Tuple Keyword Nat)] (and (= :placed (first o)) (pos? (second o))))
(refine Paid    [o (Tuple Keyword Nat)] (and (= :paid (first o)) (pos? (second o))))
(refine Shipped [o (Tuple Keyword Nat)] (and (= :shipped (first o)) (pos? (second o))))

(graph checkout
  {:final [Shipped]
   :runs 10
   :start [Placed [:placed 438]]})
