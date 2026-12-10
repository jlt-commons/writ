(ns writ.spec-demo.kiosk-unfaked-spec
  "A shell law that would write the stock file: reserve! has no fake."
  (:require [writ.spec-demo.kiosk-shell :as shell]
            [writ.spec :refer [spec ann law fake shell-law faults run called before?]]))

(spec writ.spec-demo.kiosk)

(ann total [Nat Nat -> Nat])

(law total-is-the-product (forall [q Nat p Nat] (= (* q p) (total q p))))

(fake shell/charge! (fn [card amount] :charged))

(shell-law reserves-then-charges-once
  (forall [sku String qty Nat price Nat card String]
    (let [r (run (shell/checkout sku qty price card))]
      (and (= [:Paid (* qty price)] (:result r))
           (= [[card (* qty price)]] (called r shell/charge!))
           (before? r shell/reserve! shell/charge!)))))
