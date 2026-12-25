(ns writ.spec-demo.order-count-partial-spec
  "`passes` on a join member's edges, a fn per outcome, where the join
  has its combination: the vector it passes on holds what each edge
  passes."
  (:require [writ.spec :refer [spec graph passes]]))

(spec writ.spec-demo.order-count-partial
  "Show a user's name and how many orders they have, 0 when they are missing."
  {:in    {:user-id Int}
   :out   {:done   {:name String, :count Int}
           :failed Any}
   :entry run})

(graph
  start {:ok (all fetch-user fetch-orders), :bad :failed}
  (join [fetch-user fetch-orders] {:ok [:ok :ok], :partial [:ok :error], :error [:error _]})
  {:ok render, :partial render, :error :failed}
  render {:ok :done})

(passes fetch-orders {:ok (fn [os] (count os)), :error (fn [_] 0)})
