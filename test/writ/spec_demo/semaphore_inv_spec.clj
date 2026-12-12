(ns writ.spec-demo.semaphore-inv-spec
  "quint's semaphore.qnt with its invariants proved by induction, the
  actions events drawing p from procs (`nondet p = procs.oneOf()`):
  mutex and freeWhenEmpty, each over the two of them, as Quint's
  semaphore_proofs.lean proves them by holds_by_invariants."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.semaphore :as sem]))

(spec writ.spec-demo.semaphore
  "Processes take a lock in turn."
  {:in {} :out {}})

(refine Proc (Or :p1 :p2 :p3))

(graph
  init   {:ready system}
  system {:enter system, :leave system})

;; a wait step has no fn; its ann types the states it holds
(ann system [{:critical (Set Proc), :free Bool} -> Any])

(on system {:with {p sem/procs}}
  {:enter {:when (fn [s {:keys [p]}] (sem/can-enter? s p)) :by (fn [s {:keys [p]}] (sem/enter s p))}
   :leave {:when (fn [s {:keys [p]}] (sem/can-leave? s p)) :by (fn [s {:keys [p]}] (sem/leave s p))}})

(defn mutex [s] (<= (count (:critical s)) 1))
(defn free-when-empty [s] (or (empty? (:critical s)) (not (:free s))))

(invariant mutex {system (fn [s] (mutex s))} :by [free-when-empty])
(invariant free-when-empty {system (fn [s] (free-when-empty s))} :by [mutex])
