(ns writ.spec-demo.ballot-spec
  "quint's ballot.qnt as a behaviour spec: `nondet p =
  votes.keys().oneOf()` a :with whose set depends on the state.  Veil
  finds `counted` holds in every execution of up to 2 steps; the search
  here covers every execution."
  (:require [writ.spec :refer [spec graph on always]]
            [writ.spec-demo.ballot :as ballot]))

(spec writ.spec-demo.ballot
  "Each participant votes once."
  {:in {} :out {}})

(graph
  init   {:ready system}
  system {:vote system})

(on system
  {:vote {:with {p (fn [s] (set (keys (:votes s))))}
          :when (fn [s {:keys [p]}] (ballot/can-vote? s p))
          :by   (fn [s {:keys [p]}] (ballot/vote s p))}})

(always (fn [s] (or (not (map? (:votes s))) (ballot/counted? s))))
