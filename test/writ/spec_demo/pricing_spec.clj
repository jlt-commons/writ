(ns writ.spec-demo.pricing-spec
  "Brands keep two naturals apart: a price in cents and a quantity."
  (:require [writ.spec :refer [spec ann brand graph law refine]]))

(spec writ.spec-demo.pricing {:test false})

(brand Cents Nat)
(brand Qty Nat)

(ann charge     [Cents Qty -> Cents])
(ann line-total [Line -> Total])

(refine Line {:price Cents, :qty Qty})
(refine Total Cents)

(graph pricing {})

(law charge-is-price-times-qty
  (forall [p Cents, q Qty] (= (* p q) (charge p q))))

(law a-line-costs-its-charge
  (forall [l {:price Cents, :qty Qty}] (= (* (:price l) (:qty l)) (line-total l))))
