(ns writ.spec-demo.profile-page-inv-spec
  "The profile page's invariants, through a fork and its join: every user
  id past the check is positive, and a page counts no fewer than zero
  orders.  The join's transition runs both branches from start's value;
  render's claim, a user and a list of orders, is what lets the page's
  count be shown, since render counts what it is given."
  (:require [writ.spec :refer [spec graph invariant ann]]))

(spec writ.spec-demo.profile-page
  {:in  {:user-id Int}
   :out {:done   {:name String, :count Int}
         :failed {:error Keyword}}})

(graph
  start                          {:ok (all fetch-user fetch-orders), :bad :failed}
  (join fetch-user fetch-orders) {:ok render, :error :failed}
  render                         {:ok :done})

(ann render [(Tuple {:name String} (Vec {:id Int, :total Int})) -> Any])

(invariant checked {fetch-user (fn [s] (pos? (:user-id s)))
                    fetch-orders (fn [s] (pos? (:user-id s)))
                    render (fn [p] (and (map? (first p)) (sequential? (second p))))
                    :done (fn [p] (<= 0 (:count p)))})
