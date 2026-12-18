(ns writ.spec-demo.action-notes-machine-spec
  "actionProperties.qnt's module notes again, from every state of its type, quint's init
  (x = 0, safe) among them, with no step before the machine's, so that a rank can prove
  []<><<Machine>>_x: Machine is enabled at every state and each of its steps changes x,
  so under its weak fairness rank 0 does.
  <<Machine>>_safe need not recur (Machine keeps safe as it is once true), and World's
  fairness forces no Machine step.  The model check's search covers every state from
  every input, and its lasso search agrees."
  (:require [writ.spec :refer [spec graph on temporal model-check same]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "A machine the world interrupts."
  {:in {:x (Or 0 1 2) :safe Bool} :out {}})

(graph
  system {:machine system, :world system})

(on system
  {:machine {:by (fn [s] (a/notes-machine s))}
   :world   {:by (fn [s] (a/notes-world s))}})

;; WF_vars(Machine) => []<><<Machine>>_x
(temporal machine-changes-x
  (infinitely-often (must-change (fn [s t] (same t (a/notes-machine s))) [:x]))
  :fair [[:weak :machine]]
  :rank (fn [s] 0))

;; the same with no rank: searched, by the state search and the model check's, not proved
(temporal machine-changes-x-searched
  (infinitely-often (must-change (fn [s t] (same t (a/notes-machine s))) [:x]))
  :fair [[:weak :machine]])

;; WF_vars(Machine) => []<><<Machine>>_safe: Machine from a safe state leaves safe as it is
(temporal machine-changes-safe-violated
  (infinitely-often (must-change (fn [s t] (same t (a/notes-machine s))) [:safe]))
  :fair [[:weak :machine]])

;; WF_vars(World) => []<><<Machine>>_x
(temporal machine-under-world-violated
  (infinitely-often (must-change (fn [s t] (same t (a/notes-machine s))) [:x]))
  :fair [[:weak :world]])

;; the same, by a rank World's steps do not lower: its fair obligation fails
(temporal machine-under-world-ranked-violated
  (infinitely-often (must-change (fn [s t] (same t (a/notes-machine s))) [:x]))
  :fair [[:weak :world]]
  :rank (fn [s] 0))

(model-check {})
