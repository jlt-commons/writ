(ns writ.spec-demo.crossing-mc-spec
  "The crossing model checked through its nested walk light: the search takes
  the light as its interface gives it, every lane its :out allows for
  each outcome, so the reachable set is closed under that transition, as
  the induction states it."
  (:require [writ.spec :refer [spec graph invariant model-check]]))

(spec writ.spec-demo.crossing
  {:in  {:n (Or -1 0 1 2)}
   :out {:crossed {:lane Int}, :waited Any}})

(graph
  arrive                {:ok writ.spec-demo.walk-light}
  writ.spec-demo.walk-light  {:green go, :red :waited}
  go                    {:ok :crossed})

(invariant in-lane {go (fn [s] (pos? (:lane s)))
                    :crossed (fn [c] (pos? (:lane c)))})

(model-check {})
