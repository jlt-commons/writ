(ns writ.spec-demo.drawer-spec
  "The drawer's graph, over its cash and sales: the state its steps share."
  (:require [writ.spec :refer [spec graph vars ensures changes at]]))

(spec writ.spec-demo.drawer
  {:in    {:kind Keyword, :amount Int}
   :out   {:done Any, :rejected Any}
   :entry ring})

(graph
  classify  {:sale take-cash, :refund give-cash, :bad :rejected}
  take-cash {:paid :done}
  give-cash {:refunded :done, :short :rejected})

(vars {cash Nat, sales Nat})

;; a sale puts its amount in the drawer and counts one more sale
(ensures take-cash {:paid (fn [s s' v v'] (and (= (:cash v') (+ (:cash v) (:amount s)))
                                               (= (:sales v') (inc (:sales v)))))})
(changes take-cash {:paid [:drawer cash sales]})

;; a refund pays out only what the drawer holds, and touches no sale
(changes give-cash {:refunded [:drawer cash], :short []})
(at give-cash (fn [s v] (pos? (:amount s))))
