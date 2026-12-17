(ns writ.spec-demo.action-intro-spec
  "actionProperties.qnt's module intro: x starts at 1 and steps up to 3.  increasing,
  [][x' > x]_x, holds; jumpsViolated, [][x' > x + 1]_x, does not; nextHolds, [][Next]_x,
  the spec's own next-state relation, holds.  quint's init is the first state, :in, at
  `init`, which :begin leaves as it is; the values at `system` range over the type its
  ann gives, which every event keeps, so the induction proves both that hold."
  (:require [writ.spec :refer [spec graph on ann temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "Count up from 1 to 3."
  {:in {:x (Or 1)} :out {:done Any}})

(graph
  init   {:begin system}
  system {:step system, :halt :done})

(ann system [{:x Int} -> Any])

;; quint's step is disabled at 3 (TLC, as quint runs it, does not check deadlock); writ's
;; run ends there by :halt
(on init {:begin {}})

(on system
  {:step {:when (fn [s] (a/below-3? s)) :by (fn [s] (a/inc-x s))}
   :halt {:when (fn [s] (not (a/below-3? s)))}})

;; [][x' > x]_x
(temporal increasing (always-action (fn [s t] (> (:x t) (:x s))) :keep [:x]))

;; [][x' > x + 1]_x
(temporal jumps-violated (always-action (fn [s t] (> (:x t) (inc (:x s)))) :keep [:x]))

;; [][Next]_x, Next the step's x: the state is an open record, and another key of it may hold a
;; NaN, which makes two maps built by inc-x unequal under =
(temporal next-holds (always-action (fn [s t] (and (a/below-3? s) (= (:x t) (:x (a/inc-x s))))) :keep [:x]))
