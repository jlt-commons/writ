(ns writ.spec-demo.signup-clauses-redundant-spec
  "A guard whose first clause rules out nothing: every input that reaches
  fetch-profile has a token, since validate-session lets no other by."
  (:require [writ.spec :refer [spec graph when]]))

(spec writ.spec-demo.signup
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error Any}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(when fetch-profile {:found (fn [s] (and (seq (:token s)) (pos? (:user-id s))))})
