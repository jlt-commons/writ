(ns writ.spec-demo.kiosk-bad-spec
  "The same shell laws, over a shell that breaks them."
  (:require [writ.spec-demo.kiosk-shell-bad :as shell]
            [writ.spec :refer [spec ann law fake shell-law faults run called before?]]))

(spec writ.spec-demo.kiosk)

(ann total [Nat Nat -> Nat])

(law total-is-the-product (forall [q Nat p Nat] (= (* q p) (total q p))))

(fake shell/reserve! (fn [sku qty] :reserved))
(fake shell/charge! (fn [card amount] :charged))

(shell-law reserves-then-charges-once
  (forall [sku String qty Nat price Nat card String]
    (let [r (run (shell/checkout sku qty price card))]
      (and (= [:Paid (* qty price)] (:result r))
           (= [[card (* qty price)]] (called r shell/charge!))
           (before? r shell/reserve! shell/charge!)))))

(faults each-failure-has-its-answer
  (forall [sku String qty Nat price Nat card String]
    (shell/checkout sku qty price card))
  {shell/charge! :PaymentDown
   shell/reserve! :OutOfStock})
