(ns writ.spec-demo.quint-ics23-cap-wide-spec
  "A parameter drawn from 729 maps, more than the 100 a search takes by default, taken
  each since :max-values allows 729; one of them breaks `small`."
  (:require [writ.spec :refer [spec graph on invariant model-check]]))

(spec writ.spec-demo.quint-ics23-trees
  "Draws one map."
  {:in {} :out {}})

(graph
  init  {:ready trees}
  trees {:init trees})

(on trees
  {:init {:with {m (maps-of #{1 2 3} (interval 0 8))}
          :when (fn [s _] (empty? s))
          :by   (fn [_ {:keys [m]}] {:m m})}})

(invariant small {trees (fn [s] (every? #(< % 8) (vals (:m s))))})

(model-check {:max-values 729})
