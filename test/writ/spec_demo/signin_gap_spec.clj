(ns writ.spec-demo.signin-gap-spec
  "The sign-in graph with predicates for find-account that miss an
  unknown user: no predicate holds of the error."
  (:require [writ.spec :refer [spec graph outcomes]]))

(spec writ.spec-demo.signin
  {:in  {:user-id Int, :pin Int}
   :out {:signed-in Any, :refused Any}
   :test false})

(graph
  find-account {:found check-pin, :unknown :refused}
  check-pin    {:ok :signed-in, :bad-pin :refused})

(outcomes find-account {:found (fn [r] (contains? r :account)), :unknown (fn [r] false)})
(outcomes check-pin    {:ok (fn [r] (contains? r :user)), :bad-pin (fn [r] (contains? r :error))})
