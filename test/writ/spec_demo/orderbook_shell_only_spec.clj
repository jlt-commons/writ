(ns writ.spec-demo.orderbook-shell-only-spec
  "A spec with no regular laws, only a kernel-checked shell law over a fake store."
  (:require [writ.spec-demo.orderbook-shell :as shell]
            [writ.spec :refer [spec fake store shell-law]]
            [writ.spec.vars :refer [with-vars vars-now]]))

(spec writ.spec-demo.orderbook-shell-only)

(store orders (Map Int {:sku String :qty Nat}))

(fake shell/save! (fn [id o] (swap! orders assoc id o)))

(shell-law saves-the-order-under-its-number
  (forall [sku String qty Nat n Int saved (Map Int {:sku String :qty Nat})]
    (with-vars [shell/next-id n orders saved]
      (let [[_ id] (shell/place! sku qty)]
        (and (= (inc n) id)
             (= {:sku sku :qty qty} (get (:orders (vars-now [orders])) id)))))))
