(ns writ.spec-demo.lock-spec
  "quint's testFixture/veil/lock.qnt (Apache-2.0, Copyright 2022 Informal
  Systems) as a behaviour spec: one wait step, `system`, whose every
  outcome is an event, and the action `step = { nondet p = procs.oneOf()
  any { request(p), enter(p), leave(p) } }` as an `on` with a shared
  :with.  Its runs never end (:out is empty), as a TLA+ spec's do, and its
  :in is the one state quint's `init` makes."
  (:require [writ.spec :refer [spec graph on always refine]]
            [writ.spec-demo.lock :as lock]))

(spec writ.spec-demo.lock
  "Processes take a lock in turn."
  {:in  {:stage Idle, :lock :free, :entries 0}
   :out {}})

;; quint's map from procs, each idle: its keys are the procs and no others (an extra key
;; breaks safe? from the start)
(refine Idle (Closed {:a {:at :idle, :visits 0}, :b {:at :idle, :visits 0}, :c {:at :idle, :visits 0}}))

(graph
  system {:request system, :enter system, :leave system})

(on system {:with {p lock/procs}}
  {:request {:when (fn [s {:keys [p]}] (lock/can-request? s p)) :by (fn [s {:keys [p]}] (lock/request s p))}
   :enter   {:when (fn [s {:keys [p]}] (lock/can-enter? s p))   :by (fn [s {:keys [p]}] (lock/enter s p))}
   :leave   {:when (fn [s {:keys [p]}] (lock/can-leave? s p))   :by (fn [s {:keys [p]}] (lock/leave s p))}})

(defn mutex?
  "At most one process is in its critical section."
  [s]
  (<= (count (filter #(= :critical (get-in s [:stage % :at])) lock/procs)) 1))

(defn holder?
  "The lock is held by the process in its critical section."
  [s]
  (every? #(= (= :critical (get-in s [:stage % :at])) (= [:held-by %] (:lock s))) lock/procs))

(defn safe?
  "quint's `invariant safe`."
  [s]
  (and (= lock/procs (set (keys (:stage s))))
       (mutex? s)
       (holder? s)
       (>= (:entries s) (count (filter #(pos? (get-in s [:stage % :visits])) lock/procs)))))

(always safe?)
