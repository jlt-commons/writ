(ns writ.spec-demo.enrol-spec
  "A behaviour spec whose first step is another spec, the onboarding flow."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.enrol
  "Sign a user up, then give them a seat."
  {:in  {:request {:user-id Int, :token String}}
   :out {:enrolled {:email String}
         :refused  (Or {:reason Keyword} {:error Keyword})}})

(graph
  writ.spec-demo.onboarding {:done seat, :error :refused}
  seat                      {:seated :enrolled, :full :refused})
