(ns writ.spec-demo.latch-spec
  "A behaviour spec whose steps are private fns."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.latch
  "Sign a user in by their id and a four-digit pin."
  {:in  {:user-id Int, :pin Int}
   :out {:signed-in Any, :refused Any}})

(graph
  find-account {:found check-pin, :unknown :refused}
  check-pin    {:ok :signed-in, :bad-pin :refused})
