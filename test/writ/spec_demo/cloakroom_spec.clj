(ns writ.spec-demo.cloakroom-spec
  "A behaviour spec that leaves its :out out: its outcomes are the ones
  its edges reach, and their shapes are inferred from the code, which
  the plan shows and the check holds the code to."
  (:require [writ.spec :refer [spec graph]]))

(spec writ.spec-demo.cloakroom
  "Hang a coat, and give a ticket for it."
  {:in {:coat String, :tip Int}})

(graph
  take-coat {:hung tag-coat, :refused :turned-away}
  tag-coat  {:tagged :done})
