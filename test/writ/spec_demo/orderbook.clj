(ns writ.spec-demo.orderbook
  "The order book's core: what an order saved for a sku and a quantity is.")

(defn order [sku qty] {:sku sku :qty qty})
