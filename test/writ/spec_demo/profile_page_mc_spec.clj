(ns writ.spec-demo.profile-page-mc-spec
  "The profile page model checked through its fork and join: from each of
  four requests, every interleaving of fetch-user and fetch-orders is a
  state of the search, and the reachable set is a certificate for the
  fork's, the branches' and the join's transitions."
  (:require [writ.spec :refer [spec graph invariant ann model-check]]))

(spec writ.spec-demo.profile-page
  {:in  {:user-id (Or -1 1 2 3)}
   :out {:done   {:name String, :count Int}
         :failed {:error Keyword}}})

(graph
  start                          {:ok (all fetch-user fetch-orders), :bad :failed}
  (join fetch-user fetch-orders) {:ok render, :error :failed}
  render                         {:ok :done})

(ann render [(Tuple {:name String} (Vec {:id Int, :total Int})) -> Any])

(invariant checked {fetch-user (fn [s] (pos? (:user-id s)))
                    fetch-orders (fn [s] (pos? (:user-id s)))
                    :done (fn [p] (<= 0 (:count p)))})

(model-check {})
