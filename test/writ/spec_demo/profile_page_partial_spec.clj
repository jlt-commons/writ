(ns writ.spec-demo.profile-page-partial-spec
  "A join with its combination: the page is rendered when the user is
  found, whether the orders are or not."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.profile-page-partial
  "Show a user's name and how many orders they have, or none."
  {:in  {:user-id Int}
   :out {:done   {:name String, :count Int}
         :failed Any}})

(graph
  start {:ok (all fetch-user fetch-orders), :bad :failed}
  (join [fetch-user fetch-orders] {:ok [:ok :ok], :partial [:ok :error], :error [:error _]})
  {:ok render, :partial render, :error :failed}
  render {:ok :done})
