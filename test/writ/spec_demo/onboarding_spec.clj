(ns writ.spec-demo.onboarding-spec
  "A behaviour spec: the onboarding flow as a graph of steps."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.onboarding
  "Sign a user up from an HTTP request."
  {:in  {:request {:user-id Int, :token String}}
   :out {:done  {:profile {:email String, :name String}}
         :error {:error Keyword}}})

(graph
  parse-request    {:ok validate-session, :bad :error}
  validate-session {:authorized fetch-profile, :unauthorized :error}
  fetch-profile    {:found :done, :not-found :error})
