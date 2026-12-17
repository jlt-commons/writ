(ns writ.spec-demo.quint-semaphore-env-live-spec
  "Quint's semaphore as the environment drives it, with a liveness property over its vars
  (writ-c7d.24): a process in its critical section leads to the semaphore free again.
  With leave weakly fair no fair lasso breaks it; without, a behaviour may stutter there
  forever, and the search finds that lasso."
  (:require [writ.spec :refer [spec graph on vars ann refine temporal]]
            [writ.spec-demo.quint-semaphore-env :as s]))

(spec writ.spec-demo.quint-semaphore-env
  "Processes :a, :b and :c take a semaphore in turn."
  {:in {} :out {}})

(refine Proc (Or :a :b :c))

(graph
  start  {:ready system}
  system {:enter system, :leave system})

(ann system [Any -> Any])

(on system {:with {p #{:a :b :c}}}
  {:enter {:when (fn [_ _] (s/can-enter?))           :by (fn [v {:keys [p]}] (s/enter v p))}
   :leave {:when (fn [_ {:keys [p]}] (s/can-leave? p)) :by (fn [v {:keys [p]}] (s/leave v p))}})

(vars {critical (Set Proc), free Bool})

(temporal released
  (leads-to (fn [_ v] (seq (:critical v))) (fn [_ v] (:free v)))
  :fair [[:weak :leave]])

(temporal released-unfair
  (leads-to (fn [_ v] (seq (:critical v))) (fn [_ v] (:free v))))
