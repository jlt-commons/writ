(ns writ.spec-demo.relay-spec
  "A behaviour spec whose first step computes its tag: its outcomes are
  checked by running it."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.relay
  "Send a message, now or later."
  {:in  {:id Int, :priority Int}
   :out {:now Any, :later Any}})

(graph
  classify {:urgent deliver, :normal :later}
  deliver  {:sent :now})
