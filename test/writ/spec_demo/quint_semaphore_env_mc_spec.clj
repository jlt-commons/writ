(ns writ.spec-demo.quint-semaphore-env-mc-spec
  "Quint's semaphore as the environment drives it, `mutex` alone: not inductive, but true
  of every state its runs reach, so the model checker's reachable set proves it, over the
  vars the events read and update (writ-c7d.16)."
  (:require [writ.spec :refer [spec graph on vars invariant ann refine model-check]]
            [writ.spec-demo.quint-semaphore-env :as s]))

(spec writ.spec-demo.quint-semaphore-env
  "Processes :a, :b and :c take a semaphore in turn."
  {:in {} :out {}})

(refine Proc (Or :a :b :c))

(graph
  start  {:ready system}
  system {:enter system, :leave system})

(ann system [Any -> Any])

;; action step = { nondet p = procs.oneOf(); any { enter(p), leave(p) } }
(on system {:with {p #{:a :b :c}}}
  {:enter {:when (fn [_ _] (s/can-enter?))           :by (fn [v {:keys [p]}] (s/enter v p))}
   :leave {:when (fn [_ {:keys [p]}] (s/can-leave? p)) :by (fn [v {:keys [p]}] (s/leave v p))}})

(vars {critical (Set Proc), free Bool})

;; at most one process is in its critical section
(defn mutex [v] (<= (count (:critical v)) 1))

(invariant mutex (fn [s v] (mutex v)))

(model-check {})
