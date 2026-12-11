(ns writ.spec-demo.checkout-cancel-spec
  "Every state before shipping can be cancelled, which ends a run, and
  pay takes only the exact total: few random runs ship. writ walks runs
  toward a final state the random ones missed."
  (:require [writ.spec :refer [spec ann refine graph law when]]))

(spec writ.spec-demo.checkout-cancel {:test false})

(ann pay [Placed Nat -> Paid])
(when pay (fn [o amt] (= amt (second o))))
(ann ship [Paid -> Shipped])
(ann cancel [Placed -> Cancelled])

(ann cancel [Paid -> Cancelled])

(refine Placed    [o (Tuple Keyword Nat)] (and (= :placed (first o)) (pos? (second o))))
(refine Paid      [o (Tuple Keyword Nat)] (and (= :paid (first o)) (pos? (second o))))
(refine Shipped   [o (Tuple Keyword Nat)] (and (= :shipped (first o)) (pos? (second o))))
(refine Cancelled [o (Tuple Keyword Nat)] (and (= :cancelled (first o)) (pos? (second o))))

(graph {:name checkout
        :final [Shipped Cancelled]
        :runs 3
        :start [Placed [:placed 437]]})

(law shipping-keeps-the-total (forall [o Paid] (= (second (ship o)) (second o))))
(law cancelling-keeps-the-total
  (forall [o Placed] (= (second (cancel o)) (second o))))
