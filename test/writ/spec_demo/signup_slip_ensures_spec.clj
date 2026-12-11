(ns writ.spec-demo.signup-slip-ensures-spec
  "signup-slip against one step law, `ensures`, which it breaks: Bob's profile carries Ada's id."
  (:require [writ.spec :refer [spec graph ensures]]))

(spec writ.spec-demo.signup-slip
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error {:error Keyword}}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(ensures fetch-profile {:found (fn [s s'] (= (:user-id s) (-> s' :profile :id)))})
