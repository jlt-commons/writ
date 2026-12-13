(ns writ.spec-demo.action-concurrent-adversary-spec
  "actionProperties.qnt's module concurrentTransitions with --step=adversarialStep:
  an adversary moves any machine to any state, so machinesTransitions fails."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "Three state machines, one moving at a time."
  {:in {:machines {:m1 (Or :a) :m2 (Or :a) :m3 (Or :a)}} :out {}})

(graph
  init   {:begin system}
  system {:step system})

(ann system [{:machines {:m1 (Or :a :b :c :d) :m2 (Or :a :b :c :d) :m3 (Or :a :b :c :d)}} -> Any])

(on init {:begin {}})

(on system {:with {m a/machines s [:a :b :c :d]}}
  {:step {:by (fn [x {:keys [m s]}] (a/move-machine x m s))}})

;; [][\A m \in Machines: ChangedState(m) => TransitionAction(m) \in Transitions]_state
(temporal machines-transitions
  (always-action (fn [s t] (a/machines-transition? s t)) :keep [:machines]))
