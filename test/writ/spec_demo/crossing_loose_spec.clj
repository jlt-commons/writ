(ns writ.spec-demo.crossing-loose-spec
  "The crossing through the loose walk light, whose interface allows lane 0 on
  green.  A state that breaks the invariant is reached through that
  interface only: the light's code never gives it, so it is no violation
  the search can show, and the invariant is left unproved."
  (:require [writ.spec :refer [spec graph invariant model-check]]))

(spec writ.spec-demo.crossing-loose
  {:in    {:n (Or -1 0 1 2)}
   :out   {:crossed {:lane Int}, :waited Any}})

(graph
  arrive                     {:ok writ.spec-demo.walk-light-loose}
  writ.spec-demo.walk-light-loose {:green go, :red :waited}
  go                         {:ok :crossed})

(invariant in-lane {go (fn [s] (pos? (:lane s)))})

(model-check {})
