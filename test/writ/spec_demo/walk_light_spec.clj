(ns writ.spec-demo.walk-light-spec
  "The walk light, a spec nested in the crossing: its :out gives each
  outcome a finite shape, so a search of the crossing can take every value
  it allows."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.walk-light
  {:in    {:n Int}
   :entry signal
   :out {:green {:lane (Or 1 2)}, :red {:lane (Or 0)}}})

(graph
  pick {:green :green, :red :red})
