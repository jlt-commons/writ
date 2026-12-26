(ns writ.spec-demo.orderbook-shell
  "The order book's effect shell: it numbers each order from an atom and
  saves it to the store under its number, answering with the number."
  (:require [writ.spec-demo.orderbook :as orderbook]))

(def next-id
  "The number of the last order placed."
  (atom 0))

(defn save! [id order] (spit (str "/var/orders/" id) (pr-str order)))

(defn place! [sku qty]
  (let [id (swap! next-id inc)]
    (save! id (orderbook/order sku qty))
    [:Placed id]))
