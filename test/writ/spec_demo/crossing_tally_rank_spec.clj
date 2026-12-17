(ns writ.spec-demo.crossing-tally-rank-spec
  "The crossing with its tally reaches go and crosses, proved by a rank:
  the nested walk light's transition keeps the tally (its code touches
  none of the crossing's state), and go counts the walker."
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

(ann go [{:lane (Or 1 2)} -> Any])

(temporal goes-across (leads-to go :crossed)
  :fair [[:weak go]]
  :rank {go (fn [s v] 1)})
