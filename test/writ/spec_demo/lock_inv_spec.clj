(ns writ.spec-demo.lock-inv-spec
  "quint's lock.qnt with `safe` proved by induction, the actions events
  drawing p from procs (`nondet p = procs.oneOf(); any { request(p),
  enter(p), leave(p) }`): inductive, as Veil finds it."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.lock :as lock]))

(spec writ.spec-demo.lock
  "Processes take a lock in turn."
  {:in {} :out {}})

(refine Proc (Or :a :b :c))
(refine Stage {:at (Or :idle :waiting :critical), :visits Int})
;; quint's map from procs: its keys are the procs and no others
(refine Stages (Closed {:a Stage, :b Stage, :c Stage}))

(graph
  start  {:ready system}
  system {:request system, :enter system, :leave system})

(ann system [{:stage Stages, :lock (Or :free (Tuple :held-by Proc)), :entries Int} -> Any])

(on system {:with {p lock/procs}}
  {:request {:when (fn [s {:keys [p]}] (lock/can-request? s p)) :by (fn [s {:keys [p]}] (lock/request s p))}
   :enter   {:when (fn [s {:keys [p]}] (lock/can-enter? s p))   :by (fn [s {:keys [p]}] (lock/enter s p))}
   :leave   {:when (fn [s {:keys [p]}] (lock/can-leave? s p))   :by (fn [s {:keys [p]}] (lock/leave s p))}})

(defn mutex [s] (<= (count (filter #(= :critical (:at %)) (vals (:stage s)))) 1))
(defn holder [s] (every? (fn [p] (= (= :critical (get-in s [:stage p :at])) (= [:held-by p] (:lock s)))) lock/procs))
(defn stage-keys [s] (= lock/procs (set (keys (:stage s)))))
(defn entered [s] (>= (:entries s) (count (filter #(pos? (:visits %)) (vals (:stage s))))))

(invariant safe {system (fn [s] (and (stage-keys s) (mutex s) (holder s) (entered s)))})
