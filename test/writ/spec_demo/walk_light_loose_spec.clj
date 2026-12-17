(ns writ.spec-demo.walk-light-loose-spec
  "The walk light with an interface looser than its code: green may be
  lane 0, though the code never gives it."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.walk-light-loose
  {:in    {:n Int}
   :entry signal
   :out {:green {:lane (Or 0 1 2)}, :red {:lane (Or 0)}}})

(graph
  pick {:green :green, :red :red})
