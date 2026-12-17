(ns writ.spec-demo.crossing-tally-action-spec
  "An action property of the crossing's tally by induction through the
  nested walk light: the light's transition keeps the tally, and go counts
  one more (writ-c7d.83)."
  (:require [writ.spec :refer [spec graph vars ann temporal]]))

(spec writ.spec-demo.crossing-tally
  {:in  {:n (Or -1 0 1 2)}
   :out {:crossed {:lane Int}, :waited Any}
   :entry run})

(graph
  arrive                     {:ok writ.spec-demo.walk-light}
  writ.spec-demo.walk-light  {:green go, :red :waited}
  go                         {:ok :crossed})

(vars {crossed Nat})

(ann arrive [{:n (Or -1 0 1 2)} -> Any])
(ann go [{:lane (Or 1 2)} -> Any])

;; [][crossed' >= crossed]_crossed
(temporal tally-rises
  (always-action (fn [s t v w] (<= (:crossed v) (:crossed w))) :keep (fn [s v] (:crossed v))))
