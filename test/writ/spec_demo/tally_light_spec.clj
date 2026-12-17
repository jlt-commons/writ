(ns writ.spec-demo.tally-light-spec
  "The tally light, nested in the shared crossing: it counts what it sees in
  its own var."
  (:require [writ.spec :refer [spec graph vars]]))

(spec writ.spec-demo.tally-light
  {:in    {:n Int}
   :entry signal
   :out {:green {:lane (Or 1)}, :red {:lane (Or 0)}}})

(graph
  pick {:green :green, :red :red})

(vars {seen Nat})
