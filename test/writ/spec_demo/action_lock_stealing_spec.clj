(ns writ.spec-demo.action-lock-stealing-spec
  "actionProperties.qnt's module lock with --step=stealingStep: a thread may take the
  lock from another, so lockRelease fails."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "Threads take and release a lock."
  {:in {:lock (Or :none)} :out {}})

(graph
  init   {:begin system}
  system {:acquire system})

(ann system [{:lock (Or :none "t1" "t2")} -> Any])

(on init {:begin {}})

(on system {:with {t a/threads}}
  {:acquire {:by (fn [s {:keys [t]}] (a/acquire s t))}})

;; [][lock /= NULL => lock' \in {lock, NULL}]_lock
(temporal lock-release
  (always-action (fn [s t] (or (= :none (:lock s)) (contains? #{(:lock s) :none} (:lock t)))) :keep [:lock]))
