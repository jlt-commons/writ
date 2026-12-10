(ns writ.spec-demo.signin-spec
  "A behaviour spec over steps that return plain maps: `outcomes` gives
  each outcome a predicate on the step's result."
  (:require [writ.spec :refer [spec graph outcomes]]))

(spec writ.spec-demo.signin
  "Sign a user in by their id and a four-digit pin."
  {:in  {:user-id Int, :pin Int}
   :out {:signed-in {:user String}
         :refused   {:error Keyword}}})

(graph
  find-account {:found check-pin, :unknown :refused}
  check-pin    {:ok :signed-in, :bad-pin :refused})

(defn failed? [r] (contains? r :error))

(outcomes find-account {:found (fn [r] (contains? r :account)), :unknown failed?})
(outcomes check-pin    {:ok (fn [r] (contains? r :user)), :bad-pin failed?})
