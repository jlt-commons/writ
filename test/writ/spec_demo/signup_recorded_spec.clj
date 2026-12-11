(ns writ.spec-demo.signup-recorded-spec
  "signup's spec held to a run recorded from real use whose values break
  a step law: fetch-profile handed on another user's profile."
  (:require [writ.spec :refer [spec graph ensures changes recorded]]))

(spec writ.spec-demo.signup
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error {:error Keyword}}
   :test false})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(ensures fetch-profile {:found (fn [s s'] (= (:user-id s) (-> s' :profile :id)))})
(changes fetch-profile {:found [:profile]})

(recorded "test/writ/spec_demo/signup_recorded_runs.edn")
