(ns writ.spec-demo.action-concurrent-transitions-spec
  "actionProperties.qnt's module concurrentTransitions with step: each machine takes
  only the Transitions, so machinesTransitions holds.  When every machine is at D none
  can move (TLC, as quint runs it, does not check deadlock); writ's run ends there by
  :halt."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "Three state machines, one moving at a time."
  {:in {:machines {:m1 (Or :a) :m2 (Or :a) :m3 (Or :a)}} :out {:done Any}})

(graph
  init   {:begin system}
  system {:step system, :halt :done})

(ann system [{:machines {:m1 (Or :a :b :c :d) :m2 (Or :a :b :c :d) :m3 (Or :a :b :c :d)}} -> Any])

(on init {:begin {}})

(on system {:with {m a/machines t a/transitions}}
  {:step {:when (fn [s {:keys [m t]}] (a/machine-takes? s m t))
          :by (fn [s {:keys [m t]}] (a/move-machine s m (second t)))}})

(on system {:halt {:when (fn [s] (a/all-d? s))}})

;; [][\A m \in Machines: ChangedState(m) => TransitionAction(m) \in Transitions]_state
(temporal machines-transitions
  (always-action (fn [s t] (a/machines-transition? s t)) :keep [:machines]))
