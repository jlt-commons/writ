(ns writ.spec-demo.crossing-live-spec
  "The crossing's liveness through its nested walk light: the light moves
  as its interface allows, and with every step weakly fair each walker
  crosses or waits."
  (:require [writ.spec :refer [spec graph temporal]]))

(spec writ.spec-demo.crossing
  {:in  {:n (Or -1 0 1 2)}
   :out {:crossed {:lane Int}, :waited Any}})

(graph
  arrive                     {:ok writ.spec-demo.walk-light}
  writ.spec-demo.walk-light  {:green go, :red :waited}
  go                         {:ok :crossed})

(temporal settles (eventually (or :crossed :waited))
  :fair [[:weak (or arrive writ.spec-demo.walk-light go)]])
