(ns writ.spec-demo.pricing-swapped
  "The same, with the arguments of charge the wrong way round: both are
  naturals, so the types alone cannot tell.")

(defn charge [price qty] (* price qty))

(defn line-total [line] (charge (:qty line) (:price line)))
