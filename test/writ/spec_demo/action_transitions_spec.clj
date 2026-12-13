(ns writ.spec-demo.action-transitions-spec
  "actionProperties.qnt's module transitions: a state machine over A, B, C, D that
  takes one of its Transitions at a time.  validTransitions holds; neverBackToAViolated
  does not.  D has no transition (TLC, as quint runs it, does not check deadlock); writ's
  run ends there by :halt."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "A state machine that takes only its transitions."
  {:in {:state (Or :a)} :out {:done Any}})

(graph
  init   {:begin system}
  system {:step system, :halt :done})

(ann system [{:state (Or :a :b :c :d)} -> Any])

(on init {:begin {}})

(on system {:with {t a/transitions}}
  {:step {:when (fn [s {:keys [t]}] (a/takes? s t)) :by (fn [s {:keys [t]}] (a/take-transition s t))}})

(on system {:halt {:when (fn [s] (a/at-d? s))}})

;; [][<<state, state'>> \in Transitions]_state
(temporal valid-transitions
  (always-action (fn [s t] (contains? a/transitions [(:state s) (:state t)])) :keep [:state]))

;; [][<<state, state'>> /= <<C, A>>]_state
(temporal never-back-to-a-violated
  (always-action (fn [s t] (not= [:c :a] [(:state s) (:state t)])) :keep [:state]))
