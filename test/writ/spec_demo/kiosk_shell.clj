(ns writ.spec-demo.kiosk-shell
  "The checkout's effect shell: reserve the stock, then charge the card,
  answering each failure with its own tag."
  (:require [writ.spec-demo.kiosk :as kiosk]))

(defn reserve! [sku qty] (spit (str "/var/stock/" sku) qty))

(defn charge! [card amount] (slurp (str "https://pay.invalid/" card "/" amount)))

(defn checkout [sku qty price card]
  (try
    (reserve! sku qty)
    (let [amount (kiosk/total qty price)]
      (try
        (charge! card amount)
        [:Paid amount]
        (catch Exception _ [:PaymentDown])))
    (catch Exception _ [:OutOfStock])))
