(ns writ.spec-demo.signup-slip-at-spec
  "signup-slip against one step law, `at`, which it breaks: a negative user id reaches the lookup."
  (:require [writ.spec :refer [spec graph at]]))

(spec writ.spec-demo.signup-slip
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error {:error Keyword}}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(at fetch-profile (fn [s] (not (neg? (:user-id s)))))
