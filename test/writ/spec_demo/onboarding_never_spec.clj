(ns writ.spec-demo.onboarding-never-spec
  "The onboarding graph, over onboarding-never."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.onboarding-never
  {:in  {:request {:user-id Int, :token String}}
   :out {:done Any, :error Any}
   :test false})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})
