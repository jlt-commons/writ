(ns writ.spec-demo.kiosk-shell-bad
  "A checkout that charges before it reserves, and lets a failed charge
  escape."
  (:require [writ.spec-demo.kiosk :as kiosk]))

(defn reserve! [sku qty] (spit (str "/var/stock/" sku) qty))

(defn charge! [card amount] (slurp (str "https://pay.invalid/" card "/" amount)))

(defn checkout [sku qty price card]
  (charge! card (kiosk/total qty price))
  (try
    (reserve! sku qty)
    [:Paid (kiosk/total qty price)]
    (catch Exception _ [:OutOfStock])))
