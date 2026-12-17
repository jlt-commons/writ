(ns writ.spec-demo.crossing-rank-spec
  "The crossing's progress past the light, proved by a rank: the nested
  walk light is a transition of the graph, every lane its interface allows
  on green a state at go, and from go the walker crosses, go weakly fair.
  Progress through the light itself rests on its runs ending, which its
  interface does not say, so no rank takes the light as the fair action."
  (:require [writ.spec :refer [spec graph ann temporal]]))

(spec writ.spec-demo.crossing
  {:in  {:n (Or -1 0 1 2)}
   :out {:crossed {:lane Int}, :waited Any}})

(graph
  arrive                     {:ok writ.spec-demo.walk-light}
  writ.spec-demo.walk-light  {:green go, :red :waited}
  go                         {:ok :crossed})

(ann go [{:lane (Or 1 2)} -> Any])

(temporal goes-across (leads-to go :crossed)
  :fair [[:weak go]]
  :rank {go (fn [s] 1)})

(temporal through-the-light (eventually (or :crossed :waited))
  :fair [[:weak (or arrive writ.spec-demo.walk-light go)]]
  :rank {arrive (fn [s] 3) writ.spec-demo.walk-light (fn [s] 2) go (fn [s] 1)})
