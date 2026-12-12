(ns writ.spec-demo.courier
  "Pack an order and ship it once a courier collects it.  The courier, a
  lost parcel and a customer who cancels are the environment: the code
  does not choose them.")

(defn- pack [order]
  (if (pos? (:items order)) [:packed order] [:empty order]))

(defn- ship [order]
  [:shipped (assoc order :shipped true)])
