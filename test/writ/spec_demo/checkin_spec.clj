(ns writ.spec-demo.checkin-spec
  "The check-in graph, which leaves out the waiting list the code has."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.checkin
  {:in  {:guest {:vip Bool, :nights Int}}
   :out {:checked-in Any, :refused Any}
   :test false})

(graph
  find-booking {:room hand-key, :suite hand-key, :missing :refused}
  hand-key     {:keyed :checked-in})
