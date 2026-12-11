(ns writ.spec-demo.signup-every-spec
  "signup's step laws for every outcome of a step, and an `at` for every
  step."
  (:require [writ.spec :refer [spec graph ensures changes at]]))

(spec writ.spec-demo.signup
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error Any}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})

(ensures validate-session (fn [s s'] (map? s')))
(changes validate-session [:error :user-id :token])
(at (fn [s] (map? s)))
