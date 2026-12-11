(ns writ.spec-demo.drawer-spec
  "The drawer's graph, over its cash and sales."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.drawer
  {:in    {:kind Keyword, :amount Int}
   :out   {:done Any, :rejected Any}
   :entry ring})

(graph
  classify  {:sale take-cash, :refund give-cash, :bad :rejected}
  take-cash {:paid :done}
  give-cash {:refunded :done, :short :rejected})
