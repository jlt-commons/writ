(ns writ.spec-demo.orderbook-shell-bad
  "orderbook-shell broken: it saves the order under the counter's old
  number, and answers with the new one."
  (:require [writ.spec-demo.orderbook :as orderbook]))

(def next-id
  "The number of the last order placed."
  (atom 0))

(defn save! [id order] (spit (str "/var/orders/" id) (pr-str order)))

(defn place! [sku qty]
  (save! @next-id (orderbook/order sku qty))
  [:Placed (swap! next-id inc)])
