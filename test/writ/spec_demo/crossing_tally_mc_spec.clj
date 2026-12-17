(ns writ.spec-demo.crossing-tally-mc-spec
  "The crossing's tally model checked through its nested walk light: the
  light's code touches no state of the crossing's, so across it the tally is
  as it was (writ-c7d.12), and only go counts a walker."
  (:require [writ.spec :refer [spec graph vars invariant model-check]]))

(spec writ.spec-demo.crossing-tally
  {:in  {:n (Or -1 0 1 2)}
   :out {:crossed {:lane Int}, :waited Any}
   :entry run})

(graph
  arrive                     {:ok writ.spec-demo.walk-light}
  writ.spec-demo.walk-light  {:green go, :red :waited}
  go                         {:ok :crossed})

(vars {crossed Nat})

(invariant counted {go (fn [s v] (and (pos? (:lane s)) (zero? (:crossed v))))
                    :crossed (fn [c v] (= 1 (:crossed v)))
                    :waited (fn [w v] (zero? (:crossed v)))})

(model-check {})
