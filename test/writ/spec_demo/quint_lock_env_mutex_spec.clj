(ns writ.spec-demo.quint-lock-env-mutex-spec
  "Quint's lock as the environment drives it, `mutex` alone: true of every run but not
  inductive (lock_induction.out), so the induction fails at enter with a counterexample to
  induction over the vars (writ-c7d.16)."
  (:require [writ.spec :refer [spec graph on vars invariant ann refine]]
            [writ.spec-demo.quint-lock-env :as l]))

(spec writ.spec-demo.quint-lock-env
  "Processes :a, :b and :c take a lock in turn."
  {:in {} :out {}})

(refine Proc (Or :a :b :c))
(refine Stage (Closed {:at (Or :idle :waiting :critical), :visits Int}))
(refine Stages (Closed {:a Stage, :b Stage, :c Stage}))

(graph
  start  {:ready system}
  system {:request system, :enter system, :leave system})

(ann system [Any -> Any])

(on system {:with {p #{:a :b :c}}}
  {:request {:when (fn [_ {:keys [p]}] (l/can-request? p)) :by (fn [v {:keys [p]}] (l/request v p))}
   :enter   {:when (fn [_ {:keys [p]}] (l/can-enter? p))   :by (fn [v {:keys [p]}] (l/enter v p))}
   :leave   {:when (fn [_ {:keys [p]}] (l/can-leave? p))   :by (fn [v {:keys [p]}] (l/leave v p))}})

(vars {stage Stages, lock (Or :free (Tuple :held Proc)), entries Int})

(defn mutex [v] (<= (count (filter #(= :critical (:at %)) (vals (:stage v)))) 1))

(invariant mutex (fn [s v] (mutex v)))
