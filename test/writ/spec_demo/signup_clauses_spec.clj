(ns writ.spec-demo.signup-clauses-spec
  "A guard of two clauses, each of which rules out an input the other lets
  through: a profile is found only for an id from 1 to 2."
  (:require [writ.spec :refer [spec graph when]]))

(spec writ.spec-demo.signup
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error Any}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(when fetch-profile {:found (fn [s] (and (pos? (:user-id s)) (< (:user-id s) 3)))})
