(ns writ.spec-demo.onboarding-ann-spec
  "The onboarding graph with fetch-profile's input given by its ann."
  (:require [writ.spec :refer [spec graph ann]]))

(spec writ.spec-demo.onboarding
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error Any}
   :test false})

(ann fetch-profile [{:user-id Int, :token String} -> Any])

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})
