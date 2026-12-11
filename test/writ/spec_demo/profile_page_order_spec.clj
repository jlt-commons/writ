(ns writ.spec-demo.profile-page-order-spec
  "A pattern that one order of the branches breaks: the orders may be
  fetched before the user."
  (:require [writ.spec :refer [spec graph before]]))

(spec writ.spec-demo.profile-page
  "Show a user's name and how many orders they have."
  {:in  {:user-id Int}
   :out {:done   {:name String, :count Int}
         :failed {:error Keyword}}})

(graph
  start                          {:ok (all fetch-user fetch-orders), :bad :failed}
  (join fetch-user fetch-orders) {:ok render, :error :failed}
  render                         {:ok :done})

(before fetch-user fetch-orders)
