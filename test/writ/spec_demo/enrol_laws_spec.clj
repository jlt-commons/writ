(ns writ.spec-demo.enrol-laws-spec
  "enrol with step laws on its nested spec, checked against that spec's
  interface, and on the step after it, which walks the graph."
  (:require [writ.spec :refer [spec graph ensures at]]))

(spec writ.spec-demo.enrol
  {:in  {:request {:user-id Int, :token String}}
   :out {:enrolled Any, :refused Any}})

(graph
  writ.spec-demo.onboarding {:done seat, :error :refused}
  seat                      {:seated :enrolled, :full :refused})

(ensures writ.spec-demo.onboarding {:done (fn [s s'] (string? (-> s' :profile :email)))})
(at seat (fn [s] (string? (-> s :profile :email))))
(ensures seat {:seated (fn [s s'] (= (:email s') (-> s :profile :email)))})
