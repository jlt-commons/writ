(ns writ.spec-demo.inv-sink-spec
  "The countdown never reaches fix: the invariant says no state is there.
  Its obligation from fix has a hypothesis no state meets, and holds
  vacuously, as a ranking's obligation for a transition the region never
  takes does."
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

(invariant unfixed {tick (fn [s] (<= 0 (:n s)))
                    fix  (fn [s] false)})
