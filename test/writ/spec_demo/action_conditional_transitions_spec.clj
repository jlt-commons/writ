(ns writ.spec-demo.action-conditional-transitions-spec
  "actionProperties.qnt's module conditionalTransitions: the state machine of
  transitions, with x up on A to B (below 3) and down on A to C (above -3).  abIncrements
  and onlyAcDecrements hold; cbIncrementsViolated does not.  abIncrements is not
  inductive alone (at A with x at 3 the step to B leaves x as it is, a state no run
  reaches): its induction assumes the invariant that x is at most 0 at A and C, which
  is proved by its own."
  (:require [writ.spec :refer [spec graph on ann fair temporal invariant]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "A state machine that counts its A to B and A to C transitions."
  {:in {:state (Or :a) :x (Or 0)} :out {:done Any}})

(graph
  init   {:begin system}
  system {:step system, :halt :done})

(ann system [{:state (Or :a :b :c :d) :x Int} -> Any])

(on init {:begin {}})

(on system {:with {t a/transitions}}
  {:step {:when (fn [s {:keys [t]}] (a/takes? s t))
          :by (fn [s {:keys [t]}] (assoc (a/take-transition s t) :x (a/ab-or-ac (:x s) t)))}})

(on system {:halt {:when (fn [s] (a/at-d? s))}})

;; x rises only on the way to B, which no transition leaves for A or C
(invariant not-positive-at-a-or-c {system (fn [s] (or (contains? #{:b :d} (:state s)) (<= (:x s) 0)))})

;; [][T = <<A, B>> => x' > x]_<<state, x>>
(temporal ab-increments
  (always-action (fn [s t] (or (not= [:a :b] [(:state s) (:state t)]) (> (:x t) (:x s)))) :keep [:state :x])
  :invariant not-positive-at-a-or-c)

;; [][x' < x => T = <<A, C>>]_<<state, x>>
(temporal only-ac-decrements
  (always-action (fn [s t] (or (not (< (:x t) (:x s))) (= [:a :c] [(:state s) (:state t)]))) :keep [:state :x]))

;; [][T = <<C, B>> => x' > x]_<<state, x>>
(temporal cb-increments-violated
  (always-action (fn [s t] (or (not= [:c :b] [(:state s) (:state t)]) (> (:x t) (:x s)))) :keep [:state :x]))
