(ns writ.spec-demo.quint-ics23-cap-starved-spec
  "A parameter drawn from 729 maps, all of them allowed, with a work budget too small to
  take them."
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

(model-check {:max-values 729 :max-heartbeats 50})
