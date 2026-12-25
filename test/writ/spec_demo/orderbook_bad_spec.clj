(ns writ.spec-demo.orderbook-bad-spec
  "orderbook-spec over the broken shell, which saves each order under the
  number before the one it answers with: its shell law fails."
  (:require [writ.spec-demo.orderbook-shell-bad :as shell]
            [writ.spec :refer [spec ann law fake store shell-law]]
            [writ.spec.vars :refer [with-vars vars-now]]))

(spec writ.spec-demo.orderbook)

(ann order [String Nat -> {:sku String :qty Nat}])

(law an-order-holds-its-sku-and-qty
  (forall [s String q Nat] (= {:sku s :qty q} (order s q))))

(store orders (Map Int {:sku String :qty Nat}))

(fake shell/save! (fn [id o] (swap! orders assoc id o)))

(shell-law saves-the-order-under-its-number
  (forall [sku String qty Nat n Int saved (Map Int {:sku String :qty Nat})]
    (with-vars [shell/next-id n orders saved]
      (let [[_ id] (shell/place! sku qty)]
        (and (= (inc n) id)
             (= {:sku sku :qty qty} (get (:orders (vars-now [orders])) id)))))))
