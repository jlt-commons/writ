(ns writ.spec-demo.enrol-runs-spec
  "Patterns over a graph whose first step is a nested spec: its outcomes
  are events, :writ.spec-demo.onboarding/done, and a law about a step it
  leads to walks runs."
  (:require [writ.spec :refer [spec graph never before after]]))

(spec writ.spec-demo.enrol
  {:in  {:request {:user-id Int, :token String}}
   :out {:enrolled {:email String}
         :refused  (Or {:reason Keyword} {:error Keyword})}})

(graph
  writ.spec-demo.onboarding {:done seat, :error :refused}
  seat                      {:seated :enrolled, :full :refused})

(before :writ.spec-demo.onboarding/done seat)
(never (seat (fn [s] (nil? (:profile s)))))
(after (seat (fn [s] (= "Ada" (-> s :profile :name)))) :enrolled)
