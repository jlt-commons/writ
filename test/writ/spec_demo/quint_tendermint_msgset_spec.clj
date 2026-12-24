(ns writ.spec-demo.quint-tendermint-msgset-spec
  "writ.spec-demo.quint-tendermint-msgset by induction, each obligation a law over every
  state of the type, a set of message records among it, taken to the kernel."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.quint-tendermint-msgset :as t]))

(spec writ.spec-demo.quint-tendermint-msgset
  "One correct Tendermint process at a single round."
  {:in {} :out {}})

(graph
  init   {:ready system}
  system {:prevote system :timeout system :decide system})

(refine Proc (Or "p1" "p2" "p3" "p4"))
(refine Value (Or "v0" "v1" "v2" "None"))
(refine Step (Or "propose" "prevote" "decided"))
(refine Round (Or 0 1))
(refine Pre (Closed {:src Proc :round Round :id Value}))
(refine State (Closed {:step Step :decision Value :prevotes (Set Pre)}))

(ann system [State -> Any])

(on system
  {:prevote {:with {p (fn [_] #{"p1"}) v (fn [_] #{"v0" "v1" "v2"})}
             :when (fn [s {:keys [p v]}] (some? (t/prevote s p v)))
             :by (fn [s {:keys [p v]}] (t/prevote s p v))}
   :timeout {:with {p (fn [_] #{"p1"})}
             :when (fn [s {:keys [p]}] (some? (t/timeout s p)))
             :by (fn [s {:keys [p]}] (t/timeout s p))}
   :decide {:with {v (fn [_] #{"v0" "v1"})}
            :when (fn [s {:keys [v]}] (some? (t/decide s v)))
            :by (fn [s {:keys [v]}] (t/decide s v))}})

(invariant validity {system (fn [s] (t/validity? s))})
(invariant round-0 {system (fn [s] (t/round-0? s))})

;; false laws of the same shapes, refused: a process may decide v1, and may prevote the
;; invalid v2
(invariant decides-v0 {system (fn [s] (contains? #{"v0" "None"} (:decision s)))})
(invariant no-v2 {system (fn [s] (every? #(not= "v2" (:id %)) (:prevotes s)))})
