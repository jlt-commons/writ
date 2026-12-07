(ns writ.spec-demo.pricing
  "Pricing a line of a till receipt.")

(defn charge [price qty] (* price qty))

(defn line-total [line] (charge (:price line) (:qty line)))
