(ns writ.spec-demo.order-count-raw-spec
  "`passes` on an edge into a join, with a driver, `run-raw`, that hands
  the join the orders as they are, not their count."
  (:require [writ.spec :refer [spec graph passes]]))

(spec writ.spec-demo.order-count
  "Show a user's name and how many orders they have."
  {:in    {:user-id Int}
   :out   {:done   {:name String, :count Int}
           :failed {:error Keyword}}
   :entry run-raw})

(graph
  start                          {:ok (all fetch-user fetch-orders), :bad :failed}
  (join fetch-user fetch-orders) {:ok render, :error :failed}
  render                         {:ok :done})

;; the join is handed the count of the orders, not the orders
(passes fetch-orders {:ok (fn [os] (count os))})
