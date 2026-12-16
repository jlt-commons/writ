(ns writ.spec-demo.action-append-only-log-spec
  "actionProperties.qnt's module appendOnlyLog: the log grows to three entries.
  appendOnly holds; logFrozenViolated does not.  Its step is disabled at three (TLC, as
  quint runs it, does not check deadlock); writ's run ends there by :halt.  The log is
  typed, a vector of integers or absent, as quint's Seq(int): of any map, a log holding
  ##NaN, which is not = to itself, would break appendOnly at the first step."
  (:require [writ.spec :refer [spec graph on ann temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "An append-only log."
  {:in {:log (Opt (Vec Int))} :out {:done Any}})

(graph
  init   {:begin system}
  system {:step system, :halt :done})

(ann system [{:log (Opt (Vec Int))} -> Any])

(on init {:begin {}})

(on system
  {:step {:when (fn [s] (a/log-short? s)) :by (fn [s] (a/append-entry s))}
   :halt {:when (fn [s] (not (a/log-short? s)))}})

;; [][SubSeq(log', 1, Len(log)) = log]_log
(temporal append-only
  (always-action (fn [s t] (a/log-extends? s t)) :keep [:log]))

;; [][log /= <<>> => UNCHANGED log]_log
(temporal log-frozen-violated
  (always-action (fn [s t] (or (empty? (a/log-of s)) (= (a/log-of t) (a/log-of s)))) :keep [:log]))
