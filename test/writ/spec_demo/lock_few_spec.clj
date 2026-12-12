(ns writ.spec-demo.lock-few-spec
  "lock.qnt's `val fewEntries = entries <= 1`, false (a process enters as
  often as it likes), held as an invariant: the check must find the run
  that breaks it."
  (:require [writ.spec :refer [spec graph on always]]
            [writ.spec-demo.lock :as lock]))

(spec writ.spec-demo.lock
  "Processes take a lock in turn."
  {:in  {:stage {:a {:at :idle, :visits 0}, :b {:at :idle, :visits 0}, :c {:at :idle, :visits 0}}
         :lock :free, :entries 0}
   :out {}})

(graph
  system {:request system, :enter system, :leave system})

(on system {:with {p lock/procs}}
  {:request {:when (fn [s {:keys [p]}] (lock/can-request? s p)) :by (fn [s {:keys [p]}] (lock/request s p))}
   :enter   {:when (fn [s {:keys [p]}] (lock/can-enter? s p))   :by (fn [s {:keys [p]}] (lock/enter s p))}
   :leave   {:when (fn [s {:keys [p]}] (lock/can-leave? s p))   :by (fn [s {:keys [p]}] (lock/leave s p))}})

(always (fn [s] (<= (:entries s) 1)))
