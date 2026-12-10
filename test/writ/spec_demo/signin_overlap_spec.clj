(ns writ.spec-demo.signin-overlap-spec
  "The sign-in graph with predicates for find-account that both hold of
  an error: every map is a map."
  (:require [writ.spec :refer [spec graph outcomes]]))

(spec writ.spec-demo.signin
  {:in  {:user-id Int, :pin Int}
   :out {:signed-in Any, :refused Any}
   :test false})

(graph
  find-account {:found check-pin, :unknown :refused}
  check-pin    {:ok :signed-in, :bad-pin :refused})

(outcomes find-account {:found map?, :unknown (fn [r] (contains? r :error))})
(outcomes check-pin    {:ok (fn [r] (contains? r :user)), :bad-pin (fn [r] (contains? r :error))})
