(ns writ.spec-demo.enrol-slip-spec
  "enrol with step laws that do not hold: an ensures of its nested spec
  that the spec's interface does not promise, and an invariant of seat
  that only Ada meets."
  (:require [writ.spec :refer [spec graph ensures at]]))

(spec writ.spec-demo.enrol
  {:in  {:request {:user-id Int, :token String}}
   :out {:enrolled Any, :refused Any}})

(graph
  writ.spec-demo.onboarding {:done seat, :error :refused}
  seat                      {:seated :enrolled, :full :refused})

(ensures writ.spec-demo.onboarding {:error (fn [s s'] (= :not-found (:error s')))})
(at seat (fn [s] (= "Ada" (-> s :profile :name))))
