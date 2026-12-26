(ns writ.spec-demo.orderbook-spec
  "The order book's shell run against a fake store: that it saves each
  order under the number it answers with is proved, the store and the
  shell's own counter passed as state."
  (:require [writ.spec-demo.orderbook-shell :as shell]
            [writ.spec :refer [spec ann law fake store shell-law]]
            [writ.spec.vars :refer [with-vars vars-now]]))

(spec writ.spec-demo.orderbook)

(ann order [String Nat -> {:sku String :qty Nat}])

(law an-order-holds-its-sku-and-qty
  (forall [s String q Nat] (= {:sku s :qty q} (order s q))))

(store orders (Map Int {:sku String :qty Nat}))

(fake shell/save! (fn [id o] (swap! orders assoc id o)))

;; whatever the store held and the counter stood at
(shell-law saves-the-order-under-its-number
  (forall [sku String qty Nat n Int saved (Map Int {:sku String :qty Nat})]
    (with-vars [shell/next-id n orders saved]
      (let [[_ id] (shell/place! sku qty)]
        (and (= (inc n) id)
             (= {:sku sku :qty qty} (get (:orders (vars-now [orders])) id)))))))
