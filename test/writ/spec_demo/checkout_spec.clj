(ns writ.spec-demo.checkout-spec
  "An exact guard: pay goes through only with the order's own total. A
  random amount is almost never that, so a run has to look for an amount
  the guard takes to get past :placed."
  (:require [writ.spec :refer [spec ann refine graph law]]))

(spec writ.spec-demo.checkout {:test false})

(ann pay [Placed Nat -> Paid]
  {:when (fn [o amt] (= amt (second o)))})
(ann ship [Paid -> Shipped])

(refine Placed  [o (Tuple Keyword Nat)] (and (= :placed (first o)) (pos? (second o))))
(refine Paid    [o (Tuple Keyword Nat)] (and (= :paid (first o)) (pos? (second o))))
(refine Shipped [o (Tuple Keyword Nat)] (and (= :shipped (first o)) (pos? (second o))))

(graph checkout
  {:final [Shipped]
   :runs 10
   :start [Placed [:placed 437]]})

(law shipping-keeps-the-total (forall [o Paid] (= (second (ship o)) (second o))))
