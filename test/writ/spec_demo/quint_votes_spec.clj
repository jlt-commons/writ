(ns writ.spec-demo.quint-votes-spec
  "writ.spec-demo.quint-votes by induction: conj of a record into a set of records."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.quint-votes :as t]))

(spec writ.spec-demo.quint-votes
  "Prevotes in round 0."
  {:in {} :out {}})

(graph
  init   {:ready system}
  system {:prevote system})

(refine Proc (Or "p1" "p2" "p3" "p4"))
(refine Value (Or "v0" "v1" "v2" "None"))
(refine Round (Or 0 1))
(refine Pre (Closed {:src Proc :round Round :id Value}))
(refine State (Closed {:prevotes (Set Pre)}))

(ann system [State -> Any])

(on system
  {:prevote {:with {p (fn [_] #{"p1" "p2"}) v (fn [_] #{"v0" "v1"})}
             :by (fn [s {:keys [p v]}] (t/prevote s p v))}})

(invariant round-0 {system (fn [s] (t/round-0? s))})

;; false twins: a record differing from the new one in one field
(invariant only-v0 {system (fn [s] (every? #(= "v0" (:id %)) (:prevotes s)))})
(invariant only-p1 {system (fn [s] (every? #(= "p1" (:src %)) (:prevotes s)))})

;; membership of a record: one in round 1 is never cast; its twin, the same record in round
;; 0, is cast by prevote p1 v0
(invariant no-round-1 {system (fn [s] (not (contains? (:prevotes s) {:src "p1" :round 1 :id "v0"})))})
(invariant no-p1-v0 {system (fn [s] (not (contains? (:prevotes s) {:src "p1" :round 0 :id "v0"})))})
