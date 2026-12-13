(ns writ.spec-demo.action-sticky-flag-spec
  "actionProperties.qnt's module stickyFlag: n counts to 3 and the flag is set once n
  has been 1.  flagSticks holds; neverSetViolated does not.  Its step is disabled at 3;
  writ's run ends there by :halt."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "A flag that stays set."
  {:in {:n (Or 0) :flag (Or false)} :out {:done Any}})

(graph
  init   {:begin system}
  system {:step system, :halt :done})

(ann system [{:n Int :flag Bool} -> Any])

(on init {:begin {}})

(on system
  {:step {:when (fn [s] (a/n-below-3? s)) :by (fn [s] (a/flag-step s))}
   :halt {:when (fn [s] (not (a/n-below-3? s)))}})

;; [][flag => flag']_flag
(temporal flag-sticks (always-action (fn [s t] (or (not (:flag s)) (:flag t))) :keep [:flag]))

;; [][~flag => ~flag']_flag
(temporal never-set-violated (always-action (fn [s t] (or (:flag s) (not (:flag t)))) :keep [:flag]))
