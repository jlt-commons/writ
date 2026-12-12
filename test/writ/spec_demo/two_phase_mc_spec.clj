(ns writ.spec-demo.two-phase-mc-spec
  "quint's testFixture/veil/two_phase_commit_ok.qnt (Apache-2.0, Copyright 2022
  Informal Systems) model checked: consistencyInv as an invariant of the wait step
  `system`, every state the runs reach searched.  Veil explores 288 states and finds no violation (two_phase_commit_ok.out); writ 289, the state before `init` one more."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.two-phase :as tp]))

(spec writ.spec-demo.two-phase
  "Commit a transaction over three resource managers, or abort it."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:prepare system, :abort system, :commit system,
          :decide-commit system, :decide-abort system, :add-prepared system})

(on system {:with {rm tp/resource-managers}}
  {:prepare {:when (fn [s {:keys [rm]}] (tp/can-prepare? s rm)) :by (fn [s {:keys [rm]}] (tp/prepare s rm))}
   :abort   {:when (fn [s {:keys [rm]}] (tp/can-abort? s rm))   :by (fn [s {:keys [rm]}] (tp/abort s rm))}
   :commit  {:when (fn [s {:keys [rm]}] (tp/can-commit? s rm)) :by (fn [s {:keys [rm]}] (tp/commit s rm))}})

(on system
  {:decide-commit {:when (fn [s] (tp/can-decide-commit? s)) :by (fn [s] (tp/decide-commit s))}
   :decide-abort  {:when (fn [s] (tp/can-decide-abort? s))  :by (fn [s] (tp/decide-abort s))}})

(on system {:with {rm tp/resource-managers}}
  {:add-prepared {:when (fn [s {:keys [rm]}] (tp/can-add-prepared? s rm)) :by (fn [s {:keys [rm]}] (tp/add-prepared s rm))}})

;; quint's consistencyInv: no resource manager commits while another aborted
(invariant consistent {system (fn [s] (not (and (some #{:committed} (vals (:rm s))) (some #{:aborted} (vals (:rm s))))))})

(model-check {})
