(ns writ.spec-demo.classic-tpc-live-spec
  "quint's examples/classic/distributed/TwoPhaseCommit/two_phase_commit.qnt (Apache-2.0,
  Copyright 2022 Informal Systems), its temporal property `commitStays` at
  two_phase_commit_3: once the coordinator commits it stays committed, which holds (no
  action leaves :committed)."
  (:require [writ.spec :refer [spec graph on temporal]]
            [writ.spec-demo.classic-tpc :as tpc]))

(spec writ.spec-demo.classic-tpc
  "Commit a transaction over three participants, or abort it."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:prepares system, :aborts system, :commits system,
          :decides-on-commit system, :decides-on-abort system, :receives-vote system})

(on system {:with {p tpc/participants}}
  {:prepares {:when (fn [s {:keys [p]}] (tpc/can-prepare? s p)) :by (fn [s {:keys [p]}] (tpc/prepare s p))}
   :aborts   {:when (fn [s {:keys [p]}] (tpc/can-abort? s p))   :by (fn [s {:keys [p]}] (tpc/abort s p))}
   :commits  {:when (fn [s {:keys [p]}] (tpc/can-commit? s p))  :by (fn [s {:keys [p]}] (tpc/commit s p))}})

(on system
  {:decides-on-commit {:when (fn [s] (tpc/can-decide-commit? s)) :by (fn [s] (tpc/decide-commit s))}
   :decides-on-abort  {:when (fn [s] (tpc/can-decide-abort? s))  :by (fn [s] (tpc/decide-abort s))}})

(on system {:with {p tpc/participants}}
  {:receives-vote {:when (fn [s {:keys [p]}] (tpc/can-receive-vote? s p)) :by (fn [s {:keys [p]}] (tpc/receive-vote s p))}})

(defn committed? [s] (= :committed (:coordinator s)))

;; always(coordinatorStage == Committed implies always(coordinatorStage == Committed))
(temporal commit-stays (always (=> (fn [s] (committed? s)) (always (fn [s] (committed? s))))))
