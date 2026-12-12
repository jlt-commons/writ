(ns writ.spec-demo.ticker-inv-spec
  "An invariant over a graph one of whose events draws from Nat, an
  infinite set: its obligation cannot range over every value, so the
  invariant is left unproved, saying why, whatever its other
  obligations show."
  (:require [writ.spec :refer [spec graph on invariant ann]]))

(spec writ.spec-demo.ticker
  "Count ticks from outside."
  {:in {} :out {}})

(graph
  start {:ok wait}
  wait  {:tick wait, :bump wait})

(ann wait [{:n Int} -> Any])

(on wait {:tick {:when (fn [x] (< (:n x) 3)) :by (fn [x] (update x :n inc))}
          :bump {:with {k Nat} :by (fn [x {:keys [k]}] (update x :n + k))}})

(invariant non-negative {wait (fn [s] (<= 0 (:n s)))})
