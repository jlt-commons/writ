(ns writ.spec-demo.string-records-spec
  "writ.spec-demo.string-records by induction, its state a closed record of string keys,
  each obligation a law over every state of the type, taken to the kernel."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.string-records :as t]))

(spec writ.spec-demo.string-records
  "Two owners pass coins."
  {:in {} :out {}})

(graph
  init   {:ready system}
  system {:give system})

(refine Coins (Closed {"alice" Nat "bob" Nat}))

(ann system [Coins -> Any])

(on system
  {:give {:with {p (fn [_] #{"alice" "bob"})}
          :when (fn [s {:keys [p]}] (some? (t/give s p)))
          :by (fn [s {:keys [p]}] (t/give s p))}})

(invariant two-coins {system (fn [s] (= 2 (t/total s)))})

;; a false law of the same shape, refused: alice gives bob a coin
(invariant bob-has-none {system (fn [s] (= 0 (get s "bob")))})
