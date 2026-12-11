(ns writ.spec-demo.signup-slip-changes-spec
  "signup-slip against one step law, `changes`, which it breaks: the token is dropped when the profile is found."
  (:require [writ.spec :refer [spec graph changes]]))

(spec writ.spec-demo.signup-slip
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error {:error Keyword}}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(changes fetch-profile {:found [:profile]})
