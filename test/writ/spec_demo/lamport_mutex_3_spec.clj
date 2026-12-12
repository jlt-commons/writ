(ns writ.spec-demo.lamport-mutex-3-spec
  "quint's examples/classic/distributed/LamportMutex/LamportMutex.qnt (Apache-2.0, Copyright
  2022 Informal Systems) at LamportMutex_3_10, the instance quint's examples dashboard
  verifies: three processes, runs of up to 10 steps (`quint verify --main=LamportMutex_3_10`,
  Apalache's default --max-steps 10).  quint finds no violation of Mutex, and neither does
  writ, in the 18650 states those runs reach (35 s, 3.3 GB); the bound leaves it
  inconclusive.  writ's longer random runs also reach a state where no event is enabled,
  which its deadlock law reports; quint verify does not check for deadlock.  Out of the
  default suite for its size (WRIT_SLOW=1 runs it)."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.lamport-mutex-3 :as lm]))

(spec writ.spec-demo.lamport-mutex-3
  "Three processes share a critical section by timestamped requests."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:request system, :enter system, :exit system,
          :receive-request system, :receive-ack system, :receive-release system})

(on system {:with {p lm/procs}}
  {:request {:when (fn [s {:keys [p]}] (lm/can-request? s p)) :by (fn [s {:keys [p]}] (lm/request s p))}
   :enter   {:when (fn [s {:keys [p]}] (lm/can-enter? s p))   :by (fn [s {:keys [p]}] (lm/enter s p))}
   :exit    {:when (fn [s {:keys [p]}] (lm/can-exit? s p))    :by (fn [s {:keys [p]}] (lm/exit s p))}})

(on system {:with {p lm/procs q lm/procs}}
  {:receive-request {:when (fn [s {:keys [p q]}] (lm/can-receive-request? s p q)) :by (fn [s {:keys [p q]}] (lm/receive-request s p q))}
   :receive-ack     {:when (fn [s {:keys [p q]}] (lm/can-receive-ack? s p q))     :by (fn [s {:keys [p q]}] (lm/receive-ack s p q))}
   :receive-release {:when (fn [s {:keys [p q]}] (lm/can-receive-release? s p q)) :by (fn [s {:keys [p q]}] (lm/receive-release s p q))}})

;; quint's Mutex
(invariant mutex {system (fn [s] (<= (count (:crit s)) 1))})

;; the move from `init` and 10 steps of quint's Next
(model-check {:max-steps 11})
