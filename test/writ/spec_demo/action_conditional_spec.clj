(ns writ.spec-demo.action-conditional-spec
  "actionProperties.qnt's module conditional: Machine steps x up while the kill
  switch is off, World sets x to 5 whatever it is, Toggle flips the switch.  lockstep and
  machineKeepsInv hold; killSwitchViolated and worldKeepsInvViolated do not."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "A machine, the world, and a kill switch."
  {:in {:disabled (Or false) :x (Or 0) :y (Or 0)} :out {}})

(graph
  init   {:begin system}
  system {:machine system, :world system, :toggle system})

(ann system [{:disabled Bool :x Int :y Int} -> Any])

(on init {:begin {}})

(on system
  {:machine {:when (fn [s] (a/machine-enabled? s)) :by (fn [s] (a/machine s))}
   :world   {:by (fn [s] (a/world s))}
   :toggle  {:by (fn [s] (a/toggle s))}})

;; [][disabled => UNCHANGED x]_<<disabled, x>>
(temporal kill-switch-violated
  (always-action (fn [s t] (or (not (:disabled s)) (= (:x t) (:x s)))) :keep [:disabled :x]))

;; [][x' /= x => y' = x]_<<x, y>>
(temporal lockstep
  (always-action (fn [s t] (or (= (:x t) (:x s)) (= (:y t) (:x s)))) :keep [:x :y]))

;; [][Machine => Inv']_vars
(temporal machine-keeps-inv
  (always-action (fn [s t] (or (not (a/machine? s t)) (a/inv? t))) :keep [:disabled :x :y]))

;; [][World => Inv']_vars
(temporal world-keeps-inv-violated
  (always-action (fn [s t] (or (not (a/world? s t)) (a/inv? t))) :keep [:disabled :x :y]))
