(ns writ.spec-demo.semaphore-mutex-inv-spec
  "quint's semaphore.qnt's mutex on its own: true, but not inductive (a
  state with one process in and the lock free lets another enter), so
  its obligation at enter fails with a counterexample to induction, as
  Quint's semaphore_unfinished does."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.semaphore :as sem]))

(spec writ.spec-demo.semaphore
  "Processes take a lock in turn."
  {:in {} :out {}})

(refine Proc (Or :p1 :p2 :p3))

(graph
  init   {:ready system}
  system {:enter system, :leave system})

(ann system [{:critical (Set Proc), :free Bool} -> Any])

(on system {:with {p sem/procs}}
  {:enter {:when (fn [s {:keys [p]}] (sem/can-enter? s p)) :by (fn [s {:keys [p]}] (sem/enter s p))}
   :leave {:when (fn [s {:keys [p]}] (sem/can-leave? s p)) :by (fn [s {:keys [p]}] (sem/leave s p))}})

(invariant mutex {system (fn [s] (<= (count (:critical s)) 1))})
