(ns writ.spec-demo.two-phase-spec
  "quint's two_phase_commit.qnt (Apache-2.0, Copyright 2022 Informal
  Systems) as a behaviour spec: `init` quint's init, the state the wait step `system` holds,
  each quint action an event, the three branches of quint's `step` three
  `on` forms (two drawing `rm` once for their events, as `nondet rm =
  resourceManagers.oneOf()`).  Veil's model checker explores 288 states and
  finds no violation (two_phase_commit_ok.out)."
  (:require [writ.spec :refer [spec graph on always]]
            [writ.spec-demo.two-phase :as tp]))

(spec writ.spec-demo.two-phase
  "Commit a transaction over three resource managers, or abort it."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:prepare system, :abort system, :commit system,
          :decide-commit system, :decide-abort system, :add-prepared system})

;; the resource managers' actions
(on system {:with {rm tp/resource-managers}}
  {:prepare {:when (fn [s {:keys [rm]}] (tp/can-prepare? s rm)) :by (fn [s {:keys [rm]}] (tp/prepare s rm))}
   :abort   {:when (fn [s {:keys [rm]}] (tp/can-abort? s rm))   :by (fn [s {:keys [rm]}] (tp/abort s rm))}
   :commit  {:when (fn [s {:keys [rm]}] (tp/can-commit? s rm)) :by (fn [s {:keys [rm]}] (tp/commit s rm))}})

;; the transaction manager's decisions
(on system
  {:decide-commit {:when (fn [s] (tp/can-decide-commit? s)) :by (fn [s] (tp/decide-commit s))}
   :decide-abort  {:when (fn [s] (tp/can-decide-abort? s))  :by (fn [s] (tp/decide-abort s))}})

;; the transaction manager takes in a prepared message
(on system {:with {rm tp/resource-managers}}
  {:add-prepared {:when (fn [s {:keys [rm]}] (tp/can-add-prepared? s rm)) :by (fn [s {:keys [rm]}] (tp/add-prepared s rm))}})

;; quint's consistencyInv: no resource manager commits while another aborted
(always (fn [s] (not (and (some #{:committed} (vals (:rm s))) (some #{:aborted} (vals (:rm s)))))))
