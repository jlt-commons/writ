(ns writ.spec-demo.semaphore-spec
  "quint's semaphore.qnt as a behaviour spec: `step = { nondet p =
  procs.oneOf(); any { enter(p), leave(p) } }` an `on` with a shared
  :with, `init` the first step.  mutex and freeWhenEmpty hold (they are
  true, though mutex is not inductive on its own)."
  (:require [writ.spec :refer [spec graph on always]]
            [writ.spec-demo.semaphore :as sem]))

(spec writ.spec-demo.semaphore
  "Processes take a lock in turn."
  {:in {} :out {}})

(graph
  init   {:ready system}
  system {:enter system, :leave system})

(on system {:with {p sem/procs}}
  {:enter {:when (fn [s {:keys [p]}] (sem/can-enter? s p)) :by (fn [s {:keys [p]}] (sem/enter s p))}
   :leave {:when (fn [s {:keys [p]}] (sem/can-leave? s p)) :by (fn [s {:keys [p]}] (sem/leave s p))}})

;; mutex: at most one process in its critical section
(always (fn [s] (or (nil? (:critical s)) (<= (count (:critical s)) 1))))
;; freeWhenEmpty: no process in its critical section while the lock is free
(always (fn [s] (or (empty? (:critical s)) (not (:free s)))))
