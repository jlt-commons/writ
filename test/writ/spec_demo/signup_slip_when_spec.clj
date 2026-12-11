(ns writ.spec-demo.signup-slip-when-spec
  "signup-slip against one step law, `when`, which it breaks: a blank token is authorized."
  (:require [writ.spec :refer [spec graph when]]))

(spec writ.spec-demo.signup-slip
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error {:error Keyword}}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(when validate-session {:authorized (fn [s] (seq (:token s)))})
