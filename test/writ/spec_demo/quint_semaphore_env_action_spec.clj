(ns writ.spec-demo.quint-semaphore-env-action-spec
  "Quint's semaphore as the environment drives it, with action properties over its vars
  (writ-c7d.16): one step lets at most one process in, [][#critical' <= #critical + 1]_critical,
  proved by induction with each value of the event's parameter run from the same vars;
  the set never shrinking is broken by the first leave."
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

;; [][#critical' <= #critical + 1]_critical
(temporal one-at-a-time
  (always-action (fn [s t v w] (<= (count (:critical w)) (inc (count (:critical v)))))
                 :keep (fn [s v] (:critical v))))

;; [][critical \subseteq critical']_critical
(temporal never-leaves-violated
  (always-action (fn [s t v w] (every? (:critical w) (:critical v)))
                 :keep (fn [s v] (:critical v))))
