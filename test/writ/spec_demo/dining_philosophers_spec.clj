(ns writ.spec-demo.dining-philosophers-spec
  "quint's examples/classic/distributed/DiningPhilosophers/DiningPhilosophers5.qnt
  (Apache-2.0, Copyright 2022 Informal Systems) model checked at N = 5.  quint verifies TypeOk
  and Safety (the examples' dashboard); writ finds both hold in every reachable state."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.dining-philosophers :as dp]))

(spec writ.spec-demo.dining-philosophers
  "Five philosophers share five forks."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:become-hungry system, :pick-both-forks system, :eat system, :release-forks system})

(on system {:with {p dp/philosophers}}
  {:become-hungry   {:when (fn [s {:keys [p]}] (dp/can-become-hungry? s p))   :by (fn [s {:keys [p]}] (dp/become-hungry s p))}
   :pick-both-forks {:when (fn [s {:keys [p]}] (dp/can-pick-both-forks? s p)) :by (fn [s {:keys [p]}] (dp/pick-both-forks s p))}
   :eat             {:when (fn [s {:keys [p]}] (dp/can-eat-now? s p))         :by (fn [s {:keys [p]}] (dp/eat s p))}
   :release-forks   {:when (fn [s {:keys [p]}] (dp/can-release-forks? s p))   :by (fn [s {:keys [p]}] (dp/release-forks s p))}})

(defn type-ok?
  "quint's TypeOk: every fork held is one of the table's, every pair taken names a
  philosopher and a fork held."
  [{:keys [forks taken]}]
  (and (every? dp/philosophers forks)
       (every? (fn [[p f]] (and (dp/philosophers p) (contains? forks f))) taken)))

(defn safe?
  "quint's Safety: no two neighbours eat at once, and each fork has one holder at most."
  [{:keys [forks taken states]}]
  (and (every? (fn [p] (not (and (= :eating (states p)) (= :eating (states (mod (inc p) dp/n)))))) dp/philosophers)
       (every? (fn [f] (<= (count (filter (fn [[_ g]] (= f g)) taken)) 1)) forks)))

(invariant type-ok {system (fn [s] (type-ok? s))})

(invariant safety {system (fn [s] (safe? s))})

(model-check {})
