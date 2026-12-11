(ns writ.spec-demo.front-desk-spec
  "A nested spec after a step: what enters it is checked over what
  reaches it, and what it guarantees against its interface."
  (:require [writ.spec :refer [spec graph ensures at]]))

(spec writ.spec-demo.front-desk
  {:in  {:request {:user-id Int, :token String}}
   :out {:enrolled Any, :refused Any}})

(graph
  screen                    {:ok writ.spec-demo.onboarding, :banned :refused}
  writ.spec-demo.onboarding {:done :enrolled, :error :refused})

(at writ.spec-demo.onboarding (fn [s] (pos? (-> s :request :user-id))))
(ensures writ.spec-demo.onboarding (fn [s s'] (map? s')))
