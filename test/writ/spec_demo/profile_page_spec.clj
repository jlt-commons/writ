(ns writ.spec-demo.profile-page-spec
  "A behaviour spec with two steps that run at once: `all` starts
  fetch-user and fetch-orders on what start passes on, and the join
  waits for both."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.profile-page
  "Show a user's name and how many orders they have."
  {:in  {:user-id Int}
   :out {:done   {:name String, :count Int}
         :failed {:error Keyword}}})

(graph
  start                          {:ok (all fetch-user fetch-orders), :bad :failed}
  (join fetch-user fetch-orders) {:ok render, :error :failed}
  render                         {:ok :done})
