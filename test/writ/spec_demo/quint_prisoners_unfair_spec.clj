(ns writ.spec-demo.quint-prisoners-unfair-spec
  "prisoners3 with no fairness but init's: Prisoners.tla's Liveness, <>Done, is violated;
  the counter may never be brought into the room."
  (:require [writ.spec :refer [spec graph on fair temporal]]
            [writ.spec-demo.quint-prisoners :as p]))

(spec writ.spec-demo.quint-prisoners
  "Three prisoners and two switches."
  {:in {:a-up Bool :b-up Bool} :out {}})

(graph
  init   {:ready system}
  system {:counter system, :non-counter system})

(on system
  {:counter {:by (fn [s] (p/counter-step s))}})

(on system {:with {pr p/non-counters}}
  {:non-counter {:by (fn [s {:keys [pr]}] (p/non-counter-step s pr))}})

(defn tla-done?
  "Prisoners.tla's Done: count = 4."
  [s]
  (= 4 (:count s)))

(fair :weak init)

(temporal tla-liveness (eventually (fn [s] (tla-done? s))))
