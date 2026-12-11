(ns writ.spec-demo.profile-page-runs-spec
  "Patterns over the runs of a graph with steps at once: each holds on
  every order the branches may run in."
  (:require [writ.spec :refer [spec graph before never leads-to]]))

(spec writ.spec-demo.profile-page
  "Show a user's name and how many orders they have."
  {:in  {:user-id Int}
   :out {:done   {:name String, :count Int}
         :failed {:error Keyword}}})

(graph
  start                          {:ok (all fetch-user fetch-orders), :bad :failed}
  (join fetch-user fetch-orders) {:ok render, :error :failed}
  render                         {:ok :done})

;; whichever fetch runs first, start ran before it
(before start fetch-orders)
;; every run ends
(leads-to start (or :done :failed))
;; no fetch is asked for a user id below 1
(never (fetch-orders (fn [s] (< (:user-id s) 1))))
