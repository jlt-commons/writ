(ns writ.spec-demo.inv-tick-weak-spec
  "The countdown's never-three without the strengthening it needs: true of
  every run, but not inductive on its own, so its check fails with a
  counterexample to induction."
  (:require [writ.spec :refer [spec graph vars invariant ann]]))

(spec writ.spec-demo.inv-tick
  {:in    {:n Int}
   :out   {:done Any, :refused Any}
   :entry count-down})

(graph
  start {:go tick, :bad :refused}
  tick  {:more tick, :stop :done})

(vars {total Nat})

(ann tick [{:n Int} -> Any])

(invariant never-three (fn [s v] (not= 3 (mod (:total v) 4))))
