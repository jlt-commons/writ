(ns writ.spec-demo.inv-sink-broken-spec
  "The same claim with a weaker count at tick: from -1, tick goes to fix, so
  the invariant is not inductive, whatever the obligation from fix says."
  (:require [writ.spec :refer [spec graph invariant ann]]))

(spec writ.spec-demo.inv-sink
  {:in    {:n Int}
   :out   {:done Any, :refused Any}
   :entry count-down})

(graph
  start {:go tick, :bad :refused}
  tick  {:more tick, :stop :done, :fix fix}
  fix   {:back tick})

(ann tick [{:n Int} -> Any])
(ann fix [{:n Int} -> Any])

(invariant unfixed {tick (fn [s] (<= -1 (:n s)))
                    fix  (fn [s] false)})
