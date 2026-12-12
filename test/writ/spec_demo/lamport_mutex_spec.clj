(ns writ.spec-demo.lamport-mutex-spec
  "quint's examples/classic/distributed/LamportMutex/LamportMutex.qnt (Apache-2.0, Copyright
  2022 Informal Systems), after Lamport's LamportMutex.tla, model checked for runs of up to 10
  steps, as `quint verify --init=Init --step=Next` checks LamportMutex_3_10 (Apalache's
  default --max-steps 10).  At three processes quint finds no violation of Mutex there, and
  neither does writ (18650 states; too many for the test suite).  At the two processes here
  writ finds Mutex broken in 10 steps.  The .qnt departs from the TLA+ spec: its clocks
  start at 0, not 1, so a request carries timestamp 0, which reads as no request; `beats`
  ORs `req[p][p] == req[p][q]` and `p < q` where TLA+ ANDs them; and Enter asks p to beat
  itself too, where TLA+ asks it of the others.
  quint publishes no result at two."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.lamport-mutex :as lm]))

(spec writ.spec-demo.lamport-mutex
  "Two processes share a critical section by timestamped requests."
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
